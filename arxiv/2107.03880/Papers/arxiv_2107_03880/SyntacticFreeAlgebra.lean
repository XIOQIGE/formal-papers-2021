module
/- Source paper attribution (adapted work):
   Authors: Chase Ford, Stefan Milius, and Lutz Schröder.
   Title: "Monads on Categories of Relational Structures", arXiv:2107.03880 (v1),
   https://arxiv.org/abs/2107.03880.
   Copyright © Matthew C. Ford and Stefan Milius and Lutz Schröder (2021),
   retained under CC BY 4.0.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 disclaimer of warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adapted work does not imply endorsement by the authors or licensor. -/

public import Papers.arxiv_2107_03880.RelationalLogic

/-!
# Syntactic Free Algebras, Completeness, and Cut Admissibility

We formalize the syntactic construction of free algebras `F X` in the variety `Variety T` of a
`κ`-ary relational algebraic theory `T` over an equality-expressing `λ`-ary Horn theory `H`,
together with completeness of relational logic and cut admissibility under standard Lean axioms.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `DefTerm`, `defTermRelStr`, `RelDerivable.congr`, `RelDerivable.of_hornEntails`,
  `defTermSetoid`, `FreeTermCarrier`, `freeTermQuot`, `freeTermRep`, `freeTermRelStr`,
  `freeTermHornModel`: derivably defined terms `Term_V(X)`, derivable equality `~`, and the
  quotient `H`-model `F X`.
- `defTermOp`, `freeTermInterp`, `freeTermAlg`, `freeTermQuotHom`, `freeTermQuot_op_eq`,
  `relDerivable_comp_splitting_iff`, `freeTermQuot_op_comp_splitting_eq`,
  `eval_freeTermAlg_subst_of_defDerivable`, `isModel_freeTermAlg`: independence of splitting,
  homomorphism property of the quotient map `q`, and satisfaction of all `T`-axioms in `F X`.
- `syntacticFreeAlg`, `syntacticFreeUnit`, `syntacticFreeLift`,
  `existsUnique_syntacticFreeLift_relStr`, `existsUnique_syntacticFreeLift`,
  `syntacticFreeFunctor`, `syntacticFreeAdj`: universal property of `F X` over `RelStr sig` and
  the free–forgetful adjunction `syntacticFreeFunctor T ⊣ Variety.forget T`.
- `eval_syntacticFreeUnit_of_evalDefined`, `relDerivable_iff_forall_variety_satisfies`,
  `defDerivable_iff_forall_variety_evalDefined`: completeness of relational and definedness
  judgments for `Variety T`.
- `RelDerivable.cut_context`, `DefDerivable.cut_context`, `RelDerivable.cut_hornReflection_subst`,
  `RelDerivable.cut_hornReflection`, `RelDerivable.cut_hornEntails`,
  `RelDerivable.cut_of_forall_variety_satisfies`: cut admissibility derived from completeness and
  soundness.

## Source correspondence

Corresponds to `monad-presentations.tex` (`arXiv:2107.03880v1`),
Section 4 (`S:relational-logic`, `1695–1776`), Appendix C (`3508–3885`), and Appendix D
(`4160–4172`):
- `RelDerivable.congr`, `defTermSetoid`, `freeTermRelStr`, `freeTermAlg` ↔ definitions preceding
  `thm:free-alg` (`1730–1767`).
- `relDerivable_comp_splitting_iff`, `defDerivable_op_comp_splitting`,
  `freeTermQuot_op_comp_splitting_eq` ↔ `L:ind` (`3511–3558`).
- `defTermOp`, `freeTermQuotHom`, `freeTermQuot_op_eq` ↔ remark and `C:homo` (`3560–3610`).
- `eval_freeTermAlg_subst_of_defDerivable`, `isModel_freeTermAlg`, `syntacticFreeAlg`,
  `existsUnique_syntacticFreeLift_relStr`, `syntacticFreeAdj` ↔ `thm:free-alg` (`1769–1771`,
  `3630–3808`).
- `eval_syntacticFreeUnit_of_evalDefined` ↔ `L:complete` (`3811–3884`).
- `relDerivable_iff_forall_variety_satisfies`, `defDerivable_iff_forall_variety_evalDefined` ↔
  `P:complete` (`1773–1776`, `4160–4172`).
- `RelDerivable.cut_context`, `RelDerivable.cut_hornReflection_subst`,
  `RelDerivable.cut_hornReflection`, `RelDerivable.cut_of_forall_variety_satisfies` ↔
  cut-admissibility remark `R:relational-logic` (`1695–1700`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_03880

open CategoryTheory

universe u v

/-! ### 1. Defined Terms, Derivable Equality, and the Quotient Structure `F X` -/

section QuotientModel
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  [H.ExpressesEquality] {κ : Cardinal.{u}} [Fact κ.IsRegular]

/-- Type `Term_V(X)` of derivably defined terms `t : Term T.signature X` with `X ⊢ t↓`. -/
abbrev DefTerm (T : RelAlgTheory H κ) (X : RelStr sig) : Type u :=
  { t : Term T.signature X // DefDerivable T X t }

/-- Relational structure `Term_V(X)` of derivably defined terms, with edges `X ⊢ α(f)`. -/
@[expose] def defTermRelStr (T : RelAlgTheory H κ) (X : RelStr sig) : RelStr sig where
  carrier := DefTerm T X
  edges := { e | RelDerivable T X (e.map Subtype.val) }

@[simp, grind =] theorem mem_defTermRelStr_edges_iff (T : RelAlgTheory H κ) (X : RelStr sig)
    (e : RelEdge sig (DefTerm T X)) :
    e ∈ (defTermRelStr T X).edges ↔ RelDerivable T X (e.map Subtype.val) := by rfl

/-- Congruence of relational derivability under componentwise derivable equality `Eq(f i, g i)`. -/
theorem RelDerivable.congr {T : RelAlgTheory H κ} {X : RelStr sig} {α : sig.Symbol}
    {f g : Fin (sig.arity α) → Term T.signature X}
    (hf : RelDerivable T X ⟨α, f⟩) (hg : ∀ i, DefDerivable T X (g i))
    (hfg : ∀ i, ∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H),
      RelDerivable T X (ψ.map (substPair (f i) (g i)))) :
    RelDerivable T X ⟨α, g⟩ := by
  classical
  obtain ⟨x, y, hcard, hinj, hax⟩ := HornTheory.ExpressesEquality.congr_axiom (H := H) α
  let i₀ : Fin (sig.arity α) := ⟨0, sig.arity_pos α⟩
  let τ : lam.ord.ToType → Term T.signature X := fun v ↦
    if hx : ∃ i, x i = v then f hx.choose
    else if hy : ∃ i, y i = v then g hy.choose
    else g i₀
  have hτx (i : Fin (sig.arity α)) : τ (x i) = f i := by
    have hx : ∃ j, x j = x i := ⟨i, rfl⟩
    change (if hx' : ∃ j, x j = x i then f hx'.choose else _) = f i
    rw [dite_eq_left hx]
    exact congrArg f (Sum.inl.inj (hinj hx.choose_spec))
  have hτy (i : Fin (sig.arity α)) : τ (y i) = g i := by
    have hnx : ¬ ∃ j, x j = y i := fun ⟨j, hj⟩ ↦ Sum.inl_ne_inr (hinj hj)
    have hy : ∃ j, y j = y i := ⟨i, rfl⟩
    change (if hx' : ∃ j, x j = y i then f hx'.choose
      else if hy' : ∃ j, y j = y i then g hy'.choose else g i₀) = g i
    rw [dite_eq_right hnx, dite_eq_left hy]
    exact congrArg g (Sum.inr.inj (hinj hy.choose_spec))
  have hprem : ∀ ⦃p⦄, p ∈ (⋃ i, (HornTheory.ExpressesEquality.eqEdges (H := H)).image
      (fun ψ ↦ ψ.map (substPair (x i) (y i)))) ∪ {⟨α, x⟩} → RelDerivable T X (p.map τ) := by
    rintro p (hp | rfl)
    · obtain ⟨i, ψ, hψ, rfl⟩ := Set.mem_iUnion.1 hp
      rw [RelEdge.map_comp, comp_substPair, hτx i, hτy i]
      exact hfg i ψ hψ
    · have hfx : (⟨α, x⟩ : RelEdge sig lam.ord.ToType).map τ = ⟨α, f⟩ :=
        RelEdge.mk_eq_mk_iff.2 (funext hτx)
      rwa [hfx]
  have hconcl : (⟨α, y⟩ : RelEdge sig lam.ord.ToType).map τ = ⟨α, g⟩ :=
    RelEdge.mk_eq_mk_iff.2 (funext hτy)
  exact hconcl ▸ RelDerivable.relAx hax τ hprem fun i ↦ by rw [hτy i]; exact hg i

/-- Reflexivity of derivable equality `Eq(t, t)` for any derivably defined term `t`. -/
theorem RelDerivable.eqEdges_refl {T : RelAlgTheory H κ} {X : RelStr sig} {t : Term T.signature X}
    (ht : DefDerivable T X t) :
    ∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H),
      RelDerivable T X (ψ.map (substPair t t)) := by
  intro ψ hψ
  obtain ⟨v, _, hax⟩ := HornTheory.ExpressesEquality.refl_axiom (H := H) ψ hψ
  have hmap : (ψ.map (fun _ ↦ v)).map (fun _ ↦ t) = ψ.map (substPair t t) := by
    rw [RelEdge.map_comp, substPair_self]; rfl
  exact hmap ▸ RelDerivable.relAx hax (fun _ ↦ t) (by rintro _ ⟨⟩) fun _ ↦ ht

/-- Symmetry of derivable equality: `Eq(s, t)` yields `Eq(t, s)` when `s, t` are defined. -/
theorem RelDerivable.eqEdges_symm {T : RelAlgTheory H κ} {X : RelStr sig}
    {s t : Term T.signature X} (hs : DefDerivable T X s) (ht : DefDerivable T X t)
    (hst : ∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H),
      RelDerivable T X (ψ.map (substPair s t))) :
    ∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H),
      RelDerivable T X (ψ.map (substPair t s)) := by
  intro ψ hψ
  refine RelDerivable.congr (f := fun _ ↦ s) (g := fun i ↦ substPair t s (ψ.args i))
    ?_ (fun i ↦ by cases ψ.args i <;> assumption) fun i ψ' hψ' ↦ ?_
  · have hmap : (⟨ψ.rel, fun _ ↦ s⟩ : RelEdge sig (Term T.signature X)) = ψ.map (substPair s s) :=
      RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ by simp)
    exact hmap ▸ RelDerivable.eqEdges_refl hs ψ hψ
  · cases ψ.args i
    · exact hst ψ' hψ'
    · exact RelDerivable.eqEdges_refl hs ψ' hψ'

/-- Transitivity of derivable equality `Eq(s, t)` and `Eq(t, w)` yields `Eq(s, w)`. -/
theorem RelDerivable.eqEdges_trans {T : RelAlgTheory H κ} {X : RelStr sig}
    {s t w : Term T.signature X} (hs : DefDerivable T X s) (ht : DefDerivable T X t)
    (hw : DefDerivable T X w)
    (hst : ∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H),
      RelDerivable T X (ψ.map (substPair s t)))
    (htw : ∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H),
      RelDerivable T X (ψ.map (substPair t w))) :
    ∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H),
      RelDerivable T X (ψ.map (substPair s w)) := by
  intro ψ hψ
  have hts := RelDerivable.eqEdges_symm hs ht hst
  refine RelDerivable.congr (f := fun i ↦ substPair t w (ψ.args i))
    (g := fun i ↦ substPair s w (ψ.args i))
    (htw ψ hψ) (fun i ↦ by cases ψ.args i <;> assumption) fun i ψ' hψ' ↦ ?_
  cases ψ.args i
  · exact hts ψ' hψ'
  · exact RelDerivable.eqEdges_refl hw ψ' hψ'

/-- Every Horn derivation `HornEntails H E c` over `Z` replays inside `RelDerivable T X` along
any defined edge-preserving substitution `τ : Z → Term T.signature X`. -/
theorem RelDerivable.of_hornEntails {T : RelAlgTheory H κ} {X : RelStr sig} {Z : Type v}
    {E : Set (RelEdge sig Z)} {τ : Z → Term T.signature X}
    (hE : ∀ ⦃e⦄, e ∈ E → RelDerivable T X (e.map τ))
    (hdef : ∀ z : Z, DefDerivable T X (τ z))
    {c : HornConcl sig Z} (hc : HornEntails H E c) :
    match c with
    | .rel e => RelDerivable T X (e.map τ)
    | .eq x y => ∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H),
        RelDerivable T X (ψ.map (substPair (τ x) (τ y))) := by
  induction hc with
  | base he => exact hE he
  | refl z => exact RelDerivable.eqEdges_refl (hdef z)
  | @symm x y _ ih => exact RelDerivable.eqEdges_symm (hdef x) (hdef y) ih
  | @trans x y z _ _ ih₁ ih₂ =>
    exact RelDerivable.eqEdges_trans (hdef x) (hdef y) (hdef z) ih₁ ih₂
  | @congr α f g _ _ ihf ihfg =>
    exact RelDerivable.congr ihf (fun i ↦ hdef (g i)) ihfg
  | @step φ hφ κ₀ _ ih =>
    rcases φ with ⟨prem, hlt, e₀ | ⟨lhs, rhs⟩⟩
    · simpa [HornConcl.map_rel, RelEdge.map_comp] using
        RelDerivable.relAx hφ (τ ∘ κ₀)
          (fun p hp ↦ by simpa [RelEdge.map_comp] using ih p hp) fun i ↦ hdef _
    · intro ψ hψ
      simpa [HornConcl.map_eq] using RelDerivable.relAxEq hφ hψ (τ ∘ κ₀)
        (fun p hp ↦ by simpa [RelEdge.map_comp] using ih p hp) (hdef _) (hdef _)

/-- Derivable equality `s ~ t` on `DefTerm T X`, requiring `X ⊢ ψ(s, t)` for all `ψ ∈ Eq(x, y)`. -/
def defTermSetoid (T : RelAlgTheory H κ) (X : RelStr sig) : Setoid (DefTerm T X) where
  r s t := ∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H),
    RelDerivable T X (ψ.map (substPair s.1 t.1))
  iseqv :=
    ⟨fun s ↦ RelDerivable.eqEdges_refl s.2,
     fun {s t} h ↦ RelDerivable.eqEdges_symm s.2 t.2 h,
     fun {s t w} h₁ h₂ ↦ RelDerivable.eqEdges_trans s.2 t.2 w.2 h₁ h₂⟩

@[simp, grind =] theorem defTermSetoid_rel_iff (T : RelAlgTheory H κ) (X : RelStr sig)
    (s t : DefTerm T X) :
    (defTermSetoid T X).r s t ↔
      ∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H),
        RelDerivable T X (ψ.map (substPair s.1 t.1)) := by rfl

/-- Carrier `Term_V(X) / ~` of the syntactic free algebra `F X`. -/
abbrev FreeTermCarrier (T : RelAlgTheory H κ) (X : RelStr sig) : Type u :=
  Quotient (defTermSetoid T X)

/-- Canonical quotient map `q : Term_V(X) → F X`. -/
@[expose] def freeTermQuot (T : RelAlgTheory H κ) (X : RelStr sig) :
    DefTerm T X → FreeTermCarrier T X :=
  Quotient.mk (defTermSetoid T X)

theorem freeTermQuot_eq_iff (T : RelAlgTheory H κ) (X : RelStr sig) (s t : DefTerm T X) :
    freeTermQuot T X s = freeTermQuot T X t ↔
      ∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H),
        RelDerivable T X (ψ.map (substPair s.1 t.1)) :=
  Quotient.eq (r := defTermSetoid T X)

theorem freeTermQuot_surjective (T : RelAlgTheory H κ) (X : RelStr sig) :
    Function.Surjective (freeTermQuot T X) :=
  Quotient.mk_surjective

/-- Chosen splitting `u : F X → Term_V(X)` (`Quotient.out`) of `freeTermQuot T X`. -/
noncomputable def freeTermRep (T : RelAlgTheory H κ) (X : RelStr sig) :
    FreeTermCarrier T X → DefTerm T X :=
  Quotient.out

lemma freeTermRep_def (T : RelAlgTheory H κ) (X : RelStr sig) (q : FreeTermCarrier T X) :
    freeTermRep T X q = Quotient.out q := by rfl

@[simp, grind =] theorem freeTermQuot_rep (T : RelAlgTheory H κ) (X : RelStr sig)
    (q : FreeTermCarrier T X) : freeTermQuot T X (freeTermRep T X q) = q :=
  Quotient.out_eq q

theorem defTermSetoid_rep_quot (T : RelAlgTheory H κ) (X : RelStr sig) (t : DefTerm T X) :
    (defTermSetoid T X).r (freeTermRep T X (freeTermQuot T X t)) t :=
  Quotient.exact (freeTermQuot_rep T X (freeTermQuot T X t))

/-- Relational structure `F X` on `FreeTermCarrier T X`, with edges induced along `freeTermRep`. -/
@[expose] def freeTermRelStr (T : RelAlgTheory H κ) (X : RelStr sig) : RelStr sig where
  carrier := FreeTermCarrier T X
  edges := { e | RelDerivable T X (e.map fun q ↦ (freeTermRep T X q).1) }

@[simp, grind =] theorem mem_freeTermRelStr_edges_iff (T : RelAlgTheory H κ) (X : RelStr sig)
    (e : RelEdge sig (FreeTermCarrier T X)) :
    e ∈ (freeTermRelStr T X).edges ↔
      RelDerivable T X (e.map fun q ↦ (freeTermRep T X q).1) := by rfl

/-- Independence of splitting (`L:ind`, part 1): relational derivability along two maps
`u₁, u₂ : FreeTermCarrier T X → DefTerm T X` with `∀ q, freeTermQuot T X (u₁ q) = ... (u₂ q)`
is equivalent for every edge `e`. -/
theorem relDerivable_comp_splitting_iff {T : RelAlgTheory H κ} {X : RelStr sig}
    {u₁ u₂ : FreeTermCarrier T X → DefTerm T X}
    (hu : ∀ q, freeTermQuot T X (u₁ q) = freeTermQuot T X (u₂ q))
    (e : RelEdge sig (FreeTermCarrier T X)) :
    RelDerivable T X (e.map fun q ↦ (u₁ q).1) ↔
      RelDerivable T X (e.map fun q ↦ (u₂ q).1) := by
  refine ⟨fun h ↦ RelDerivable.congr h (fun i ↦ (u₂ (e.args i)).2) fun i ↦ ?_,
    fun h ↦ RelDerivable.congr h (fun i ↦ (u₁ (e.args i)).2) fun i ↦ ?_⟩
  · exact (freeTermQuot_eq_iff T X _ _).1 (hu (e.args i))
  · exact (freeTermQuot_eq_iff T X _ _).1 (hu (e.args i)).symm

/-- Edge membership in `freeTermRelStr T X` agrees with derivability along any splitting `u`. -/
theorem mem_freeTermRelStr_edges_iff_of_section {T : RelAlgTheory H κ} {X : RelStr sig}
    {u : FreeTermCarrier T X → DefTerm T X} (hu : ∀ q, freeTermQuot T X (u q) = q)
    (e : RelEdge sig (FreeTermCarrier T X)) :
    e ∈ (freeTermRelStr T X).edges ↔ RelDerivable T X (e.map fun q ↦ (u q).1) :=
  relDerivable_comp_splitting_iff (fun q ↦ (freeTermQuot_rep T X q).trans (hu q).symm) e

/-- The quotient map `freeTermQuot T X` both preserves and reflects edges between
`defTermRelStr T X` and `freeTermRelStr T X`. -/
theorem mem_freeTermRelStr_edges_map_quot_iff (T : RelAlgTheory H κ)
    (X : RelStr sig) (e : RelEdge sig (DefTerm T X)) :
    e.map (freeTermQuot T X) ∈ (freeTermRelStr T X).edges ↔
      RelDerivable T X (e.map Subtype.val) := by
  rw [mem_freeTermRelStr_edges_iff, RelEdge.map_comp]
  refine ⟨fun h ↦ RelDerivable.congr h (fun i ↦ (e.args i).2) fun i ↦ ?_,
    fun h ↦ RelDerivable.congr h (fun i ↦ (freeTermRep T X (freeTermQuot T X (e.args i))).2)
      fun i ↦ ?_⟩
  · exact (defTermSetoid_rel_iff T X _ _).1 (defTermSetoid_rep_quot T X (e.args i))
  · exact (defTermSetoid_rel_iff T X _ _).1
      ((defTermSetoid T X).symm (defTermSetoid_rep_quot T X (e.args i)))

/-- `freeTermRelStr T X` is a model of the Horn theory `H` (using both `(RelAx)` and `(RelAxEq)`).
-/
theorem isModel_freeTermRelStr (T : RelAlgTheory H κ) (X : RelStr sig) :
    H.IsModel (freeTermRelStr T X) := by
  rintro ⟨prem, hlt, c | ⟨lhs, rhs⟩⟩ hφ κ₀ hprem
  · let κ' : lam.ord.ToType → FreeTermCarrier T X := κ₀
    let τ : lam.ord.ToType → Term T.signature X := fun v ↦ (freeTermRep T X (κ' v)).1
    have hax := RelDerivable.relAx hφ τ
      (fun p hp ↦ by
        have hp' : (p.map κ').map (fun q ↦ (freeTermRep T X q).1) ∈
            { e | RelDerivable T X e } :=
          (mem_freeTermRelStr_edges_iff T X (p.map κ')).1 (hprem p hp)
        exact (RelEdge.map_comp (fun q ↦ (freeTermRep T X q).1) κ' p) ▸ hp')
      fun i ↦ (freeTermRep T X (κ' (c.args i))).2
    have hc' : c.map κ' ∈ (freeTermRelStr T X).edges :=
      (mem_freeTermRelStr_edges_iff T X (c.map κ')).2 <|
        (RelEdge.map_comp (fun q ↦ (freeTermRep T X q).1) κ' c).symm ▸ hax
    exact hc'
  · change κ₀ lhs = κ₀ rhs
    rw [← freeTermQuot_rep T X (κ₀ lhs), ← freeTermQuot_rep T X (κ₀ rhs)]
    refine (freeTermQuot_eq_iff T X _ _).2 fun ψ hψ ↦ ?_
    let κ' : lam.ord.ToType → FreeTermCarrier T X := κ₀
    let τ : lam.ord.ToType → Term T.signature X := fun v ↦ (freeTermRep T X (κ' v)).1
    exact RelDerivable.relAxEq hφ hψ τ
      (fun p hp ↦ by
        have hp' := (mem_freeTermRelStr_edges_iff T X (p.map κ')).1 (hprem p hp)
        exact (RelEdge.map_comp (fun q ↦ (freeTermRep T X q).1) κ' p) ▸ hp')
      (freeTermRep T X (κ' lhs)).2 (freeTermRep T X (κ' rhs)).2

/-- Quotient Horn model `F X : HornModel H` of derivably defined terms modulo `~`. -/
@[expose] def freeTermHornModel (T : RelAlgTheory H κ) (X : RelStr sig) : HornModel H :=
  ⟨freeTermRelStr T X, isModel_freeTermRelStr T X⟩

end QuotientModel

/-! ### 2. `Σ`-Algebra Structure on `F X`, `C:homo`, and `T`-Model Property (`thm:free-alg`) -/

section FreeAlgebraConstruction
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  [H.ExpressesEquality] {κ : Cardinal.{u}} [Fact κ.IsRegular]

/-- Applying operation `σ` to any relation-preserving tuple `g : arity σ ⟶ defTermRelStr T X`
produces a derivably defined term `σ(g) ∈ Term_V(X)`. -/
theorem defDerivable_op_of_relHom {T : RelAlgTheory H κ} {X : RelStr sig} (σ : T.signature.Op)
    (g : (T.signature.arity σ).obj ⟶ defTermRelStr T X) :
    DefDerivable T X (.op σ fun i ↦ (g i).1) :=
  (defDerivable_op_iff σ fun i ↦ (g i).1).2 fun a ha ↦ by
    have hmap := (mem_defTermRelStr_edges_iff T X (a.map g)).1 (g.map_edges ha)
    exact (RelEdge.map_comp (Subtype.val : DefTerm T X → Term T.signature X) g a) ▸ hmap

/-- Operation morphism `σ_{Term_V(X)} : [arity σ, defTermRelStr T X] ⟶ defTermRelStr T X`. -/
def defTermOp (T : RelAlgTheory H κ) (X : RelStr sig) (σ : T.signature.Op) :
    relInternalHom (T.signature.arity σ).obj (defTermRelStr T X) ⟶ defTermRelStr T X where
  toFun g := ⟨.op σ fun i ↦ (g i).1, defDerivable_op_of_relHom σ g⟩
  map_edges' e he := by
    change RelDerivable T X ⟨e.rel, fun i ↦ .op σ fun j ↦ ((e.args i) j).1⟩
    exact RelDerivable.mor e.rel σ (fun i j ↦ ((e.args i) j).1)
      (fun j ↦ (mem_defTermRelStr_edges_iff T X _).1
        ((mem_relInternalHom_edges_iff _ _ e).1 he j))
      fun i ↦ defDerivable_op_of_relHom σ (e.args i)

@[simp, grind =] lemma defTermOp_apply (T : RelAlgTheory H κ) (X : RelStr sig)
    (σ : T.signature.Op) (g : (T.signature.arity σ).obj ⟶ defTermRelStr T X) :
    (defTermOp T X σ g).1 = .op σ fun i ↦ (g i).1 := by rfl

/-- Independence of splitting (`L:ind`, part 2, definedness): for any splitting `u` and
`g : arity σ ⟶ (freeTermHornModel T X).obj`, `σ(u ∘ g)` is derivably defined. -/
theorem defDerivable_op_comp_splitting {T : RelAlgTheory H κ} {X : RelStr sig}
    {σ : T.signature.Op} {u : FreeTermCarrier T X → DefTerm T X}
    (hu : ∀ q, freeTermQuot T X (u q) = q)
    (g : (T.signature.arity σ).obj ⟶ (freeTermHornModel T X).obj) :
    DefDerivable T X (.op σ fun i ↦ (u (g i)).1) :=
  (defDerivable_op_iff σ fun i ↦ (u (g i)).1).2 fun a ha ↦ by
    have hedge : a.map g ∈ (freeTermRelStr T X).edges := g.map_edges ha
    have hder := (mem_freeTermRelStr_edges_iff_of_section hu (a.map g)).1 hedge
    exact (RelEdge.map_comp (fun q ↦ (u q).1) g a) ▸ hder

/-- Independence of splitting (`L:ind`, part 2, quotient class): `[σ(u₁ ∘ g)] = [σ(u₂ ∘ g)]`
whenever `u₁, u₂` agree after `freeTermQuot T X`. -/
theorem freeTermQuot_op_comp_splitting_eq {T : RelAlgTheory H κ} {X : RelStr sig}
    {σ : T.signature.Op} {u₁ u₂ : FreeTermCarrier T X → DefTerm T X}
    (hu : ∀ q, freeTermQuot T X (u₁ q) = freeTermQuot T X (u₂ q))
    (g : (T.signature.arity σ).obj ⟶ (freeTermHornModel T X).obj)
    (h₁ : DefDerivable T X (.op σ fun i ↦ (u₁ (g i)).1))
    (h₂ : DefDerivable T X (.op σ fun i ↦ (u₂ (g i)).1)) :
    freeTermQuot T X ⟨.op σ fun i ↦ (u₁ (g i)).1, h₁⟩ =
      freeTermQuot T X ⟨.op σ fun i ↦ (u₂ (g i)).1, h₂⟩ := by
  refine (freeTermQuot_eq_iff T X _ _).2 fun ψ hψ ↦ ?_
  have hmap : ψ.map (substPair (Term.op σ fun i ↦ (u₁ (g i)).1)
      (Term.op σ fun i ↦ (u₂ (g i)).1)) =
      ⟨ψ.rel, fun k ↦ .op σ fun j ↦ substPair (u₁ (g j)).1 (u₂ (g j)).1 (ψ.args k)⟩ := by
    refine RelEdge.mk_eq_mk_iff.2 (funext fun k ↦ ?_)
    change substPair (Term.op σ fun i ↦ (u₁ (g i)).1)
      (Term.op σ fun i ↦ (u₂ (g i)).1) (ψ.args k) = _
    cases ψ.args k <;> simp
  rw [hmap]
  refine RelDerivable.mor ψ.rel σ (fun k j ↦ substPair (u₁ (g j)).1 (u₂ (g j)).1 (ψ.args k))
    (fun j ↦ ?_) fun k ↦ ?_
  · have hcomp : (⟨ψ.rel, fun k ↦ substPair (u₁ (g j)).1 (u₂ (g j)).1 (ψ.args k)⟩ :
        RelEdge sig (Term T.signature X)) = ψ.map (substPair (u₁ (g j)).1 (u₂ (g j)).1) := rfl
    rw [hcomp]
    exact (freeTermQuot_eq_iff T X _ _).1 (hu (g j)) ψ hψ
  · cases ψ.args k <;> assumption

/-- Operation interpretation `σ_{F X} : [arity σ, F X] ⟶ F X` in `HornModel H`. -/
noncomputable def freeTermInterp (T : RelAlgTheory H κ) (X : RelStr sig) (σ : T.signature.Op) :
    (hornInternalHom H (T.signature.arity σ)).obj (freeTermHornModel T X) ⟶
      freeTermHornModel T X :=
  ObjectProperty.homMk
    { toFun := fun (g : (T.signature.arity σ).obj ⟶ (freeTermHornModel T X).obj) ↦
        freeTermQuot T X ⟨.op σ fun i ↦ (freeTermRep T X (g i)).1,
          defDerivable_op_comp_splitting (freeTermQuot_rep T X) g⟩
      map_edges' := fun e he ↦ by
        let e' : RelEdge sig
            (relInternalHom (T.signature.arity σ).obj (freeTermHornModel T X).obj) := e
        let f (i : Fin (sig.arity e.rel)) : DefTerm T X :=
          ⟨.op σ fun j ↦ (freeTermRep T X ((e'.args i) j)).1,
            defDerivable_op_comp_splitting (freeTermQuot_rep T X) (e'.args i)⟩
        have hmap : e'.map (fun g ↦ freeTermQuot T X
            ⟨.op σ fun i ↦ (freeTermRep T X (g i)).1,
              defDerivable_op_comp_splitting (freeTermQuot_rep T X) g⟩) =
            (⟨e.rel, f⟩ : RelEdge sig (DefTerm T X)).map (freeTermQuot T X) := by
          rfl
        change (e'.map fun (g : (T.signature.arity σ).obj ⟶ (freeTermHornModel T X).obj) ↦
            freeTermQuot T X ⟨.op σ fun i ↦ (freeTermRep T X (g i)).1,
              defDerivable_op_comp_splitting (freeTermQuot_rep T X) g⟩) ∈
          (freeTermRelStr T X).edges
        rw [hmap, mem_freeTermRelStr_edges_map_quot_iff]
        change RelDerivable T X
          ⟨e.rel, fun i ↦ .op σ fun j ↦ (freeTermRep T X ((e'.args i) j)).1⟩
        exact RelDerivable.mor e.rel σ (fun i j ↦ (freeTermRep T X ((e'.args i) j)).1)
          (fun j ↦ (mem_freeTermRelStr_edges_iff T X _).1
            ((mem_relInternalHom_edges_iff _ _ e').1 he j))
          fun i ↦ (f i).2 }

@[simp, grind =] theorem freeTermInterp_apply (T : RelAlgTheory H κ) (X : RelStr sig)
    (σ : T.signature.Op) (g : (T.signature.arity σ).obj ⟶ (freeTermHornModel T X).obj)
    (h : DefDerivable T X (.op σ fun i ↦ (freeTermRep T X (g i)).1) :=
      defDerivable_op_comp_splitting (freeTermQuot_rep T X) g) :
    (freeTermInterp T X σ).hom g =
      freeTermQuot T X ⟨.op σ fun i ↦ (freeTermRep T X (g i)).1, h⟩ := by rfl

/-- Syntactic quotient `T.signature`-algebra `F X` on `freeTermHornModel T X`. -/
@[expose] noncomputable def freeTermAlg (T : RelAlgTheory H κ) (X : RelStr sig) :
    AlgSigma T.signature where
  carrier := freeTermHornModel T X
  interp := freeTermInterp T X

@[simp, grind =] lemma freeTermAlg_carrier (T : RelAlgTheory H κ) (X : RelStr sig) :
    (freeTermAlg T X).carrier = freeTermHornModel T X := rfl

@[simp, grind =] lemma freeTermAlg_interp (T : RelAlgTheory H κ) (X : RelStr sig)
    (σ : T.signature.Op) : (freeTermAlg T X).interp σ = freeTermInterp T X σ := rfl

/-- Relation-preserving quotient morphism `q : defTermRelStr T X ⟶ (freeTermHornModel T X).obj`
(`C:homo`, part 1). -/
def freeTermQuotHom (T : RelAlgTheory H κ) (X : RelStr sig) :
    defTermRelStr T X ⟶ (freeTermHornModel T X).obj where
  toFun := freeTermQuot T X
  map_edges' e he := (mem_freeTermRelStr_edges_map_quot_iff T X e).2 he

@[simp, grind =] lemma freeTermQuotHom_apply (T : RelAlgTheory H κ) (X : RelStr sig)
    (t : DefTerm T X) : freeTermQuotHom T X t = freeTermQuot T X t := by rfl

/-- Homomorphism compatibility `q(σ(g)) = σ_{F X}(q ∘ g)` (`C:homo`, part 2). -/
theorem freeTermQuot_op_eq (T : RelAlgTheory H κ) (X : RelStr sig) (σ : T.signature.Op)
    (g : (T.signature.arity σ).obj ⟶ defTermRelStr T X) :
    freeTermQuot T X (defTermOp T X σ g) =
      ((freeTermAlg T X).interp σ).hom (g ≫ freeTermQuotHom T X) := by
  change freeTermQuot T X (defTermOp T X σ g) =
    (freeTermInterp T X σ).hom (g ≫ freeTermQuotHom T X)
  rw [freeTermInterp_apply]
  refine (freeTermQuot_eq_iff T X _ _).2 fun ψ hψ ↦ ?_
  have hmap : ψ.map (substPair (defTermOp T X σ g).1
      (Term.op σ fun i ↦ (freeTermRep T X ((g ≫ freeTermQuotHom T X) i)).1)) =
      ⟨ψ.rel, fun k ↦ .op σ fun j ↦ substPair (g j).1
        (freeTermRep T X (freeTermQuot T X (g j))).1 (ψ.args k)⟩ := by
    refine RelEdge.mk_eq_mk_iff.2 (funext fun k ↦ ?_)
    change substPair (Term.op σ fun i ↦ (g i).1)
      (Term.op σ fun i ↦ (freeTermRep T X (freeTermQuot T X (g i))).1) (ψ.args k) = _
    cases ψ.args k <;> simp
  change RelDerivable T X
    (ψ.map (substPair (defTermOp T X σ g).1
      (Term.op σ fun i ↦ (freeTermRep T X ((g ≫ freeTermQuotHom T X) i)).1)))
  rw [hmap]
  refine RelDerivable.mor ψ.rel σ
    (fun k j ↦ substPair (g j).1 (freeTermRep T X (freeTermQuot T X (g j))).1 (ψ.args k))
    (fun j ↦ ?_) fun k ↦ ?_
  · have hcomp : (⟨ψ.rel, fun k ↦ substPair (g j).1
        (freeTermRep T X (freeTermQuot T X (g j))).1 (ψ.args k)⟩ :
        RelEdge sig (Term T.signature X)) =
        ψ.map (substPair (g j).1 (freeTermRep T X (freeTermQuot T X (g j))).1) := rfl
    rw [hcomp]
    exact (defTermSetoid_rel_iff T X _ _).1
      ((defTermSetoid T X).symm (defTermSetoid_rep_quot T X (g j))) ψ hψ
  · cases ψ.args k
    · exact (defTermOp T X σ g).2
    · exact defDerivable_op_comp_splitting (freeTermQuot_rep T X) (g ≫ freeTermQuotHom T X)

/-- Core evaluation identity in `F X` (`eq:qtau` in `thm:free-alg`): whenever
`τ : V → Term T.signature X` sends `y ↦ (freeTermRep T X (e y)).1` and `r₀.subst τ` is
derivably defined, `r₀` evaluates in `freeTermAlg T X` under `e` to `[r₀.subst τ]`. -/
theorem eval_freeTermAlg_subst_of_defDerivable {T : RelAlgTheory H κ} {X : RelStr sig}
    {V : Type u} (e : V → freeTermAlg T X) {r₀ : Term T.signature V}
    (hr : DefDerivable T X (r₀.subst fun y ↦ (freeTermRep T X (e y)).1)) :
    Eval (freeTermAlg T X) e r₀ (freeTermQuot T X ⟨r₀.subst _, hr⟩) := by
  induction r₀ with
  | var y =>
    let e' : V → FreeTermCarrier T X := e
    let τ : V → Term T.signature X := fun z ↦ (freeTermRep T X (e' z)).1
    have hvar : (Term.var y : Term T.signature V).subst τ = (freeTermRep T X (e' y)).1 :=
      Term.subst_var τ y
    have hs : freeTermQuot T X ⟨(Term.var y : Term T.signature V).subst τ, hr⟩ =
        freeTermQuot T X (freeTermRep T X (e' y)) :=
      congrArg (freeTermQuot T X) (Subtype.ext hvar)
    rw [hs, freeTermQuot_rep]
    exact Eval.var y
  | op σ k ih =>
    let τ : V → Term T.signature X := fun y ↦ (freeTermRep T X (e y)).1
    have hr' : DefDerivable T X (.op σ fun j ↦ (k j).subst τ) := by
      rwa [← Term.subst_op τ σ k]
    have h_arg (j : T.signature.arity σ) :
        DefDerivable T X ((k j).subst τ) :=
      hr'.op_arg j
    let g : (T.signature.arity σ).obj ⟶ defTermRelStr T X :=
      ⟨fun j ↦ ⟨(k j).subst τ, h_arg j⟩,
        fun a ha ↦ (mem_defTermRelStr_edges_iff T X _).2 <|
          (RelEdge.map_comp (Subtype.val : DefTerm T X → Term T.signature X) _ a) ▸
            hr'.arity ha⟩
    let vals : (T.signature.arity σ).obj.carrier → (freeTermAlg T X).carrier.obj.carrier :=
      fun j ↦ freeTermQuot T X (g j)
    have hedges : ∀ ⦃a : RelEdge sig (T.signature.arity σ)⦄,
        a ∈ (T.signature.arity σ).obj.edges →
        a.map vals ∈ (freeTermAlg T X).carrier.obj.edges := fun a ha ↦ by
      have hmem : (a.map g).map (freeTermQuot T X) ∈ (freeTermRelStr T X).edges :=
        (mem_freeTermRelStr_edges_map_quot_iff T X (a.map g)).2 <|
          (RelEdge.map_comp (Subtype.val : DefTerm T X → Term T.signature X) _ a) ▸
            hr'.arity ha
      have hcomp : a.map vals = (a.map g).map (freeTermQuot T X) :=
        (RelEdge.map_comp (freeTermQuot T X) g a).symm
      change a.map vals ∈ (freeTermRelStr T X).edges
      rw [hcomp]
      exact hmem
    let vals_hom : (T.signature.arity σ).obj ⟶ (freeTermHornModel T X).obj := ⟨vals, hedges⟩
    have hop_eq : ((freeTermAlg T X).interp σ).hom vals_hom =
        freeTermQuot T X ⟨Term.subst τ (.op σ k), hr⟩ := by
      have hg : vals_hom = g ≫ freeTermQuotHom T X := rfl
      have h1 : ((freeTermAlg T X).interp σ).hom vals_hom =
          ((freeTermAlg T X).interp σ).hom (g ≫ freeTermQuotHom T X) :=
        congrArg ((freeTermAlg T X).interp σ).hom hg
      exact h1.trans ((freeTermQuot_op_eq T X σ g).symm.trans
        (congrArg (freeTermQuot T X) (Subtype.ext (Term.subst_op τ σ k).symm)))
    rw [← hop_eq]
    exact Eval.op (A := freeTermAlg T X) (e₀ := e) σ k vals (fun j ↦ ih j (h_arg j)) hedges

/-- `freeTermAlg T X` satisfies every relational axiom of `T` (`thm:free-alg`, Part 1). -/
theorem isModel_freeTermAlg (T : RelAlgTheory H κ) (X : RelStr sig) :
    T.IsModel (freeTermAlg T X) := by
  rw [RelAlgTheory.isModel_iff]
  intro ax hax
  rw [AlgSigma.satisfies_iff_exists_vals]
  intro v
  let τ : ax.ctx → Term T.signature X := fun y ↦ (freeTermRep T X (v.hom y)).1
  have hτ_def : ∀ y : ax.ctx, DefDerivable T X (τ y) :=
    fun y ↦ (freeTermRep T X (v.hom y)).2
  have hτ_edges : ∀ ⦃a : RelEdge sig ax.ctx⦄,
      a ∈ ax.ctx.obj.edges → RelDerivable T X (a.map τ) := fun a ha ↦
    (RelEdge.map_comp (fun q ↦ (freeTermRep T X q).1) v.hom a) ▸
      (mem_freeTermRelStr_edges_iff T X (a.map v.hom)).1 (v.hom.map_edges ha)
  have harg_def (i : Fin (sig.arity ax.edge.rel)) :
      DefDerivable T X ((ax.edge.args i).subst τ) :=
    defDerivable_subst_of_mem_axiom_subterms hax hτ_edges hτ_def
      ((Term.mem_tupleSubterms_iff _ _).2 ⟨i, Term.mem_subterms_self _⟩)
  let e_def : RelEdge sig (DefTerm T X) :=
    ⟨ax.edge.rel, fun i ↦ ⟨(ax.edge.args i).subst τ, harg_def i⟩⟩
  refine ⟨fun i ↦ freeTermQuot T X (e_def.args i),
    fun i ↦ eval_freeTermAlg_subst_of_defDerivable v.hom (harg_def i), ?_⟩
  change e_def.map (freeTermQuot T X) ∈ (freeTermRelStr T X).edges
  rw [mem_freeTermRelStr_edges_map_quot_iff]
  exact RelDerivable.ax hax τ hτ_edges hτ_def

end FreeAlgebraConstruction

/-! ### 3. Universal Property of `F X` and Free–Forgetful Adjunction (`thm:free-alg`) -/

section FreePropertyAndAdjunction
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  [H.ExpressesEquality] {κ : Cardinal.{u}} [Fact κ.IsRegular]

private lemma exists_ne_of_expressesEquality (H : HornTheory sig lam) [H.ExpressesEquality] :
    ∃ x y : lam.ord.ToType, x ≠ y := by
  obtain ⟨ψ₀, _⟩ := HornTheory.ExpressesEquality.eqEdges_nonempty (H := H)
  obtain ⟨x, y, _, hinj, _⟩ := HornTheory.ExpressesEquality.congr_axiom (H := H) ψ₀.rel
  let i₀ : Fin (sig.arity ψ₀.rel) := ⟨0, sig.arity_pos ψ₀.rel⟩
  exact ⟨x i₀, y i₀, fun h ↦ Sum.inl_ne_inr (hinj h)⟩

private lemma models_eqEdges_iff_eq_of_expressesEquality (M : HornModel H) (a b : M) :
    (∀ ψ ∈ HornTheory.ExpressesEquality.eqEdges (H := H),
      M.1.Models (ψ.map (substPair a b))) ↔ a = b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x₀, y₀, hxy⟩ := exists_ne_of_expressesEquality H
    classical
    let g : lam.ord.ToType → M := fun z ↦ if z = y₀ then b else a
    have hgx : g x₀ = a := ite_eq_right_iff.mpr (fun heq ↦ absurd heq hxy)
    have hgy : g y₀ = b := ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)
    have hs := (HornTheory.ExpressesEquality.entails_eq (H := H) x₀ y₀).sound M.2 g ?_
    · simpa [HornConcl.map_eq, RelStr.satisfiesConcl_eq, hgx, hgy] using hs
    · rintro _ ⟨ψ, hψ, rfl⟩
      have hmap : (ψ.map (substPair x₀ y₀)).map g = ψ.map (substPair a b) := by
        rw [RelEdge.map_comp, comp_substPair, hgx, hgy]
      rw [hmap]
      exact h ψ hψ
  · rintro rfl ψ hψ
    obtain ⟨v, _, hax⟩ := HornTheory.ExpressesEquality.refl_axiom (H := H) ψ hψ
    have hm := M.2 _ hax (fun _ ↦ a) (by rintro _ ⟨⟩)
    have hmap : (ψ.map (fun _ ↦ v)).map (fun _ ↦ a) = ψ.map (substPair a a) := by
      rw [RelEdge.map_comp, substPair_self]; rfl
    simpa [HornConcl.map_rel, hmap] using hm

/-- Syntactic free `T`-algebra `F X` in `Variety T` generated by `X : RelStr sig`. -/
@[expose] noncomputable def syntacticFreeAlg (T : RelAlgTheory H κ) (X : RelStr sig) : Variety T :=
  ⟨freeTermAlg T X, isModel_freeTermAlg T X⟩

/-- Universal unit morphism `η_X : X ⟶ F X` sending `x ↦ [x]`. -/
def syntacticFreeUnit (T : RelAlgTheory H κ) (X : RelStr sig) :
    X ⟶ (syntacticFreeAlg T X).obj.carrier.obj where
  toFun x := freeTermQuot T X ⟨.var x, .var x⟩
  map_edges' e he := by
    let e₀ : RelEdge sig (DefTerm T X) := e.map fun x ↦ ⟨.var x, .var x⟩
    change e₀.map (freeTermQuot T X) ∈ (freeTermRelStr T X).edges
    rw [mem_freeTermRelStr_edges_map_quot_iff]
    exact (RelEdge.map_comp (Subtype.val : DefTerm T X → Term T.signature X) _ e) ▸
      RelDerivable.ctx he

@[simp, grind =] lemma syntacticFreeUnit_apply (T : RelAlgTheory H κ) (X : RelStr sig) (x : X) :
    syntacticFreeUnit T X x = freeTermQuot T X ⟨.var x, .var x⟩ := by rfl

private noncomputable def syntacticFreeLiftFun (T : RelAlgTheory H κ) (X : RelStr sig)
    (A : Variety T) (f : X ⟶ A.obj.carrier.obj) : FreeTermCarrier T X → A :=
  Quotient.lift (fun t : DefTerm T X ↦ evalVal A.obj f t.1 (t.2.sound A f)) fun s t hst ↦ by
    refine (models_eqEdges_iff_eq_of_expressesEquality A.obj.carrier _ _).1 fun ψ hψ ↦ ?_
    have hsat := ((freeTermQuot_eq_iff T X s t).1 (Quotient.sound hst) ψ hψ).sound A f
    have harg : (⟨ψ.rel, fun i ↦ evalVal A.obj f ((ψ.map (substPair s.1 t.1)).args i)
        (hsat.evalDefined i)⟩ : RelEdge sig A) =
        ψ.map (substPair (evalVal A.obj f s.1 (s.2.sound A f))
          (evalVal A.obj f t.1 (t.2.sound A f))) := by
      refine RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ ?_)
      have harg_i : (ψ.map (substPair s.1 t.1)).args i = substPair s.1 t.1 (ψ.args i) := rfl
      cases h : ψ.args i
      · have hs1 : substPair s.1 t.1 (ψ.args i) = s.1 := by rw [h, substPair_false]
        have hs2 : substPair (evalVal A.obj f s.1 (s.2.sound A f))
            (evalVal A.obj f t.1 (t.2.sound A f)) (ψ.args i) =
            evalVal A.obj f s.1 (s.2.sound A f) := by rw [h, substPair_false]
        have heval : Eval A.obj f ((ψ.map (substPair s.1 t.1)).args i)
            (evalVal A.obj f s.1 (s.2.sound A f)) := by
          rw [harg_i, hs1]
          exact evalVal_spec A.obj f s.1 (s.2.sound A f)
        have hlhs : evalVal A.obj f ((ψ.map (substPair s.1 t.1)).args i) (hsat.evalDefined i) =
            evalVal A.obj f s.1 (s.2.sound A f) := heval.evalVal_eq
        have hrhs : (ψ.map (substPair (evalVal A.obj f s.1 (s.2.sound A f))
            (evalVal A.obj f t.1 (t.2.sound A f)))).args i =
            evalVal A.obj f s.1 (s.2.sound A f) :=
          (RelEdge.map_args_apply _ _ i).trans hs2
        exact hlhs.trans hrhs.symm
      · have ht1 : substPair s.1 t.1 (ψ.args i) = t.1 := by rw [h, substPair_true]
        have ht2 : substPair (evalVal A.obj f s.1 (s.2.sound A f))
            (evalVal A.obj f t.1 (t.2.sound A f)) (ψ.args i) =
            evalVal A.obj f t.1 (t.2.sound A f) := by rw [h, substPair_true]
        have heval : Eval A.obj f ((ψ.map (substPair s.1 t.1)).args i)
            (evalVal A.obj f t.1 (t.2.sound A f)) := by
          rw [harg_i, ht1]
          exact evalVal_spec A.obj f t.1 (t.2.sound A f)
        have hlhs : evalVal A.obj f ((ψ.map (substPair s.1 t.1)).args i) (hsat.evalDefined i) =
            evalVal A.obj f t.1 (t.2.sound A f) := heval.evalVal_eq
        have hrhs : (ψ.map (substPair (evalVal A.obj f s.1 (s.2.sound A f))
            (evalVal A.obj f t.1 (t.2.sound A f)))).args i =
            evalVal A.obj f t.1 (t.2.sound A f) :=
          (RelEdge.map_args_apply _ _ i).trans ht2
        exact hlhs.trans hrhs.symm
    exact harg ▸ hsat.mem_edges

/-- Universal extension `f̄ : syntacticFreeAlg T X ⟶ A` in `Variety T` of `f : X ⟶ A`. -/
noncomputable def syntacticFreeLift (T : RelAlgTheory H κ) (X : RelStr sig) (A : Variety T)
    (f : X ⟶ A.obj.carrier.obj) : syntacticFreeAlg T X ⟶ A :=
  let liftRel : (freeTermHornModel T X).obj ⟶ A.obj.carrier.obj :=
    { toFun := syntacticFreeLiftFun T X A f
      map_edges' := fun e he ↦ by
        have hsat := ((mem_freeTermRelStr_edges_iff T X e).1 he).sound A f
        have hmap : (⟨e.rel, fun i ↦ evalVal A.obj f (freeTermRep T X (e.args i)).1
            (hsat.evalDefined i)⟩ : RelEdge sig A) =
            e.map (syntacticFreeLiftFun T X A f) := by
          refine RelEdge.mk_eq_mk_iff.2 (funext fun i ↦ ?_)
          let q : FreeTermCarrier T X := e.args i
          let r : DefTerm T X := freeTermRep T X q
          have hqr : freeTermQuot T X r = q := freeTermQuot_rep T X q
          have hq : syntacticFreeLiftFun T X A f q =
              evalVal A.obj f r.1 (r.2.sound A f) := by
            rw [← hqr]
            rfl
          exact (evalVal_spec A.obj f r.1 (hsat.evalDefined i)).evalVal_eq.trans hq.symm
        exact hmap ▸ hsat.mem_edges }
  ObjectProperty.homMk
    { hom := ObjectProperty.homMk liftRel
      comm := fun σ ↦ by
        ext1
        refine RelStr.hom_ext fun (g : (T.signature.arity σ).obj ⟶ (freeTermHornModel T X).obj) ↦
          ?_
        let t : Term T.signature X := .op σ fun i ↦ (freeTermRep T X (g i)).1
        have ht_def : DefDerivable T X t :=
          defDerivable_op_comp_splitting (freeTermQuot_rep T X) g
        have ht_eval : EvalDefined A.obj f t := ht_def.sound A f
        change syntacticFreeLiftFun T X A f (freeTermQuot T X ⟨t, ht_def⟩) =
          (A.obj.interp σ).hom (g ≫ liftRel)
        have hval : syntacticFreeLiftFun T X A f (freeTermQuot T X ⟨t, ht_def⟩) =
            evalVal A.obj f t ht_eval := rfl
        rw [hval, evalVal_op A.obj f σ _ ht_eval]
        congr 1; apply RelStr.hom_ext; intro i
        change evalVal A.obj f (freeTermRep T X (g i)).1 (ht_eval.op_arg i) =
          liftRel (g i)
        let q : FreeTermCarrier T X := g i
        let r : DefTerm T X := freeTermRep T X q
        have hqr : freeTermQuot T X r = q := freeTermQuot_rep T X q
        have hq : liftRel q = evalVal A.obj f r.1 (r.2.sound A f) := by
          change syntacticFreeLiftFun T X A f q = _
          rw [← hqr]
          rfl
        exact (evalVal_spec A.obj f r.1 _).evalVal_eq.trans hq.symm }

@[simp, grind =] theorem syntacticFreeLift_apply_quot (T : RelAlgTheory H κ) (X : RelStr sig)
    (A : Variety T) (f : X ⟶ A.obj.carrier.obj) (t : DefTerm T X)
    (ht : EvalDefined A.obj f t.1 := t.2.sound A f) :
    (syntacticFreeLift T X A f).hom (freeTermQuot T X t) = evalVal A.obj f t.1 ht := by
  change syntacticFreeLiftFun T X A f (freeTermQuot T X t) = _
  exact (evalVal_spec A.obj f t.1 (t.2.sound A f)).evalVal_eq

@[simp, grind =] theorem syntacticFreeUnit_comp_lift (T : RelAlgTheory H κ) (X : RelStr sig)
    (A : Variety T) (f : X ⟶ A.obj.carrier.obj) :
    syntacticFreeUnit T X ≫ (syntacticFreeLift T X A f).hom.hom.hom = f := by
  ext x
  change (syntacticFreeLift T X A f).hom (freeTermQuot T X ⟨.var x, .var x⟩) = f x
  rw [syntacticFreeLift_apply_quot]
  exact evalVal_var A.obj f x _

/-- Uniqueness of the universal extension out of `syntacticFreeAlg T X` (`thm:free-alg`). -/
theorem syntacticFreeLift_uniq (T : RelAlgTheory H κ) (X : RelStr sig) (A : Variety T)
    (f : X ⟶ A.obj.carrier.obj) (m : syntacticFreeAlg T X ⟶ A)
    (hm : syntacticFreeUnit T X ≫ m.hom.hom.hom = f) :
    m = syntacticFreeLift T X A f := by
  suffices hpt : ∀ (t₀ : Term T.signature X) (ht : DefDerivable T X t₀),
      m.hom (freeTermQuot T X ⟨t₀, ht⟩) = evalVal A.obj f t₀ (ht.sound A f) by
    apply ObjectProperty.hom_ext; apply AlgSigma.hom_ext; ext1; ext q
    obtain ⟨t, rfl⟩ := freeTermQuot_surjective T X q
    exact (hpt t.1 t.2).trans (syntacticFreeLift_apply_quot T X A f t _).symm
  intro t₀ ht
  induction t₀ with
  | var x =>
    have hm_x := DFunLike.congr_fun hm x
    change m.hom (freeTermQuot T X ⟨.var x, .var x⟩) = f x at hm_x
    exact (congrArg m.hom (congrArg (freeTermQuot T X) (Subtype.ext rfl))).trans
      (hm_x.trans (evalVal_var A.obj f x _).symm)
  | op σ k ih =>
    let g : (T.signature.arity σ).obj ⟶ defTermRelStr T X :=
      ⟨fun i ↦ ⟨k i, ht.op_arg i⟩, fun a ha ↦ (mem_defTermRelStr_edges_iff T X _).2 <|
        (RelEdge.map_comp (Subtype.val : DefTerm T X → Term T.signature X) _ a) ▸
          ht.arity ha⟩
    let g' : (T.signature.arity σ).obj ⟶ (syntacticFreeAlg T X).obj.carrier.obj :=
      g ≫ freeTermQuotHom T X
    have hq : freeTermQuot T X ⟨.op σ k, ht⟩ =
        ((syntacticFreeAlg T X).obj.interp σ).hom g' := by
      change freeTermQuot T X ⟨.op σ k, ht⟩ =
        ((freeTermAlg T X).interp σ).hom (g ≫ freeTermQuotHom T X)
      rw [← freeTermQuot_op_eq T X σ g]
      exact congrArg (freeTermQuot T X) (Subtype.ext rfl)
    have hcomm : m.hom.hom.hom (((syntacticFreeAlg T X).obj.interp σ).hom g') =
        (A.obj.interp σ).hom (g' ≫ m.hom.hom.hom) :=
      m.hom.comm_apply σ g'
    change m.hom (freeTermQuot T X ⟨.op σ k, ht⟩) = evalVal A.obj f (.op σ k) (ht.sound A f)
    rw [hq]
    change m.hom.hom.hom (((syntacticFreeAlg T X).obj.interp σ).hom g') = _
    rw [hcomm, evalVal_op A.obj f σ k (ht.sound A f)]
    congr 1; apply RelStr.hom_ext; intro i
    exact ih i (ht.op_arg i)

/-- Universal property of `syntacticFreeAlg T X` over an arbitrary `X : RelStr sig`
(`thm:free-alg`). -/
theorem existsUnique_syntacticFreeLift_relStr (T : RelAlgTheory H κ) (X : RelStr sig)
    (A : Variety T) (f : X ⟶ A.obj.carrier.obj) :
    ∃! m : syntacticFreeAlg T X ⟶ A, syntacticFreeUnit T X ≫ m.hom.hom.hom = f :=
  ⟨syntacticFreeLift T X A f, syntacticFreeUnit_comp_lift T X A f,
    fun _ hm ↦ syntacticFreeLift_uniq T X A f _ hm⟩

/-- Universal property of `syntacticFreeAlg T X.obj` in `Variety T` for `X : HornModel H`. -/
theorem existsUnique_syntacticFreeLift (T : RelAlgTheory H κ) (X : HornModel H) (A : Variety T)
    (f : X ⟶ (Variety.forget T).obj A) :
    ∃! m : syntacticFreeAlg T X.obj ⟶ A,
      ObjectProperty.homMk (syntacticFreeUnit T X.obj) ≫ (Variety.forget T).map m = f :=
  ⟨syntacticFreeLift T X.obj A f.hom,
    ObjectProperty.hom_ext _ (syntacticFreeUnit_comp_lift T X.obj A f.hom),
    fun m hm ↦ syntacticFreeLift_uniq T X.obj A f.hom m (congrArg InducedCategory.Hom.hom hm)⟩

/-- Syntactic free `T`-algebra functor `HornModel H ⥤ Variety T`. -/
@[expose] noncomputable def syntacticFreeFunctor (T : RelAlgTheory H κ) :
    HornModel H ⥤ Variety T where
  obj X := syntacticFreeAlg T X.obj
  map {X Y} g := syntacticFreeLift T X.obj (syntacticFreeAlg T Y.obj)
    (g.hom ≫ syntacticFreeUnit T Y.obj)
  map_id X := (syntacticFreeLift_uniq T X.obj _ (𝟙 X.obj ≫ syntacticFreeUnit T X.obj) (𝟙 _)
    (by simp)).symm
  map_comp {X Y Z} g h := by
    refine (syntacticFreeLift_uniq T X.obj (syntacticFreeAlg T Z.obj)
      ((g ≫ h).hom ≫ syntacticFreeUnit T Z.obj)
      (syntacticFreeLift T X.obj (syntacticFreeAlg T Y.obj) (g.hom ≫ syntacticFreeUnit T Y.obj) ≫
        syntacticFreeLift T Y.obj (syntacticFreeAlg T Z.obj)
          (h.hom ≫ syntacticFreeUnit T Z.obj))
      ?_).symm
    have hl₁ := syntacticFreeUnit_comp_lift T X.obj (syntacticFreeAlg T Y.obj)
      (g.hom ≫ syntacticFreeUnit T Y.obj)
    have hl₂ := syntacticFreeUnit_comp_lift T Y.obj (syntacticFreeAlg T Z.obj)
      (h.hom ≫ syntacticFreeUnit T Z.obj)
    change syntacticFreeUnit T X.obj ≫
        ((syntacticFreeLift T X.obj (syntacticFreeAlg T Y.obj)
            (g.hom ≫ syntacticFreeUnit T Y.obj)).hom.hom.hom ≫
          (syntacticFreeLift T Y.obj (syntacticFreeAlg T Z.obj)
            (h.hom ≫ syntacticFreeUnit T Z.obj)).hom.hom.hom) =
      (g.hom ≫ h.hom) ≫ syntacticFreeUnit T Z.obj
    rw [← Category.assoc, hl₁, Category.assoc, hl₂, ← Category.assoc]

@[grind =] lemma syntacticFreeFunctor_obj (T : RelAlgTheory H κ) (X : HornModel H) :
    (syntacticFreeFunctor T).obj X = syntacticFreeAlg T X.obj := rfl

@[simp, grind =] theorem syntacticFreeFunctor_map_apply_quot (T : RelAlgTheory H κ)
    {X Y : HornModel H} (g : X ⟶ Y) (t : DefTerm T X.obj)
    (ht : EvalDefined (syntacticFreeAlg T Y.obj).obj (g.hom ≫ syntacticFreeUnit T Y.obj) t.1 :=
      t.2.sound (syntacticFreeAlg T Y.obj) (g.hom ≫ syntacticFreeUnit T Y.obj)) :
    ((syntacticFreeFunctor T).map g).hom (freeTermQuot T X.obj t) =
      evalVal (syntacticFreeAlg T Y.obj).obj (g.hom ≫ syntacticFreeUnit T Y.obj) t.1 ht :=
  syntacticFreeLift_apply_quot T X.obj (syntacticFreeAlg T Y.obj) _ t ht

/-- Syntactic free–forgetful adjunction `syntacticFreeFunctor T ⊣ Variety.forget T`. -/
noncomputable def syntacticFreeAdj (T : RelAlgTheory H κ) :
    syntacticFreeFunctor T ⊣ Variety.forget T :=
  Adjunction.mkOfHomEquiv
    { homEquiv X A :=
        { toFun m := ObjectProperty.homMk (syntacticFreeUnit T X.obj) ≫ (Variety.forget T).map m
          invFun f := syntacticFreeLift T X.obj A f.hom
          left_inv m := (syntacticFreeLift_uniq T X.obj A _ m
            (congrArg InducedCategory.Hom.hom rfl)).symm
          right_inv f := ObjectProperty.hom_ext _ (syntacticFreeUnit_comp_lift T X.obj A f.hom) }
      homEquiv_naturality_left_symm {X Y A} g f := by
        let mg : syntacticFreeAlg T X.obj ⟶ syntacticFreeAlg T Y.obj :=
          (syntacticFreeFunctor T).map g
        let f' : Y.obj ⟶ A.obj.carrier.obj := f.hom
        refine (syntacticFreeLift_uniq T X.obj A (g.hom ≫ f')
          (mg ≫ syntacticFreeLift T Y.obj A f') ?_).symm
        have hl₁ := syntacticFreeUnit_comp_lift T X.obj (syntacticFreeAlg T Y.obj)
          (g.hom ≫ syntacticFreeUnit T Y.obj)
        have hl₂ := syntacticFreeUnit_comp_lift T Y.obj A f'
        change syntacticFreeUnit T X.obj ≫
            ((syntacticFreeLift T X.obj (syntacticFreeAlg T Y.obj)
              (g.hom ≫ syntacticFreeUnit T Y.obj)).hom.hom.hom ≫
              (syntacticFreeLift T Y.obj A f').hom.hom.hom) =
          g.hom ≫ f'
        rw [← Category.assoc, hl₁, Category.assoc, hl₂]
      homEquiv_naturality_right {X A B} m h := by
        let u : X ⟶ (Variety.forget T).obj ((syntacticFreeFunctor T).obj X) :=
          ObjectProperty.homMk (syntacticFreeUnit T X.obj)
        change u ≫ (Variety.forget T).map (m ≫ h) =
          (u ≫ (Variety.forget T).map m) ≫ (Variety.forget T).map h
        rw [CategoryTheory.Functor.map_comp, Category.assoc] }

@[simp, grind =] theorem syntacticFreeAdj_unit_app (T : RelAlgTheory H κ) (X : HornModel H) :
    (syntacticFreeAdj T).unit.app X = ObjectProperty.homMk (syntacticFreeUnit T X.obj) := by
  change ObjectProperty.homMk (syntacticFreeUnit T X.obj) ≫
    (Variety.forget T).map (𝟙 (syntacticFreeAlg T X.obj)) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

@[simp, grind =] theorem syntacticFreeAdj_homEquiv_symm_apply (T : RelAlgTheory H κ)
    {X : HornModel H} {A : Variety T} (f : X ⟶ (Variety.forget T).obj A) :
    ((syntacticFreeAdj T).homEquiv X A).symm f = syntacticFreeLift T X.obj A f.hom := by
  refine ((syntacticFreeAdj T).homEquiv X A).injective ?_
  rw [Equiv.apply_symm_apply]
  have hunit : (syntacticFreeAdj T).unit.app X = ObjectProperty.homMk (syntacticFreeUnit T X.obj) :=
    syntacticFreeAdj_unit_app T X
  have hhom : ((syntacticFreeAdj T).homEquiv X A) (syntacticFreeLift T X.obj A f.hom) =
      (syntacticFreeAdj T).unit.app X ≫
        (Variety.forget T).map (syntacticFreeLift T X.obj A f.hom) :=
    Adjunction.homEquiv_apply (syntacticFreeAdj T) X A (syntacticFreeLift T X.obj A f.hom)
  rw [hhom, hunit]
  exact ObjectProperty.hom_ext _ (syntacticFreeUnit_comp_lift T X.obj A f.hom).symm

end FreePropertyAndAdjunction

/-! ### 4. Completeness (`L:complete`, `P:complete`) and Cut Admissibility -/

section CompletenessAndCut
variable {sig : RelSignature.{u}} {lam : Cardinal.{u}} {H : HornTheory sig lam}
  [H.ExpressesEquality] {κ : Cardinal.{u}} [Fact κ.IsRegular]

omit [H.ExpressesEquality] in
private lemma evalVal_congr_env {S₀ : AlgSignature H κ} {A : AlgSigma S₀} {V : Type u}
    {e₁ e₂ : V → A} (he : e₁ = e₂) (t : Term S₀ V)
    (h₁ : EvalDefined A e₁ t) (h₂ : EvalDefined A e₂ t) :
    evalVal A e₁ t h₁ = evalVal A e₂ t h₂ := by
  subst he
  exact (evalVal_spec A _ t h₁).evalVal_eq

/-- Completeness lemma (`L:complete`): if `t : Term T.signature X` is defined in `F X` under
`syntacticFreeUnit T X`, then `X ⊢ t↓` is derivable and `η_X^#(t) = [t]`. -/
theorem eval_syntacticFreeUnit_of_evalDefined {T : RelAlgTheory H κ} {X : RelStr sig}
    {t : Term T.signature X}
    (ht : EvalDefined (syntacticFreeAlg T X).obj (syntacticFreeUnit T X) t) :
    ∃ h : DefDerivable T X t,
      evalVal (syntacticFreeAlg T X).obj (syntacticFreeUnit T X) t ht =
        freeTermQuot T X ⟨t, h⟩ := by
  induction t with
  | var x =>
    exact ⟨.var x, (evalVal_var (syntacticFreeAlg T X).obj (syntacticFreeUnit T X) x ht).trans
      (syntacticFreeUnit_apply T X x)⟩
  | op σ m ih =>
    choose h_arg heq_arg using fun i ↦ ih i (ht.op_arg i)
    let g : (T.signature.arity σ).obj ⟶ defTermRelStr T X :=
      ⟨fun i ↦ ⟨m i, h_arg i⟩, fun a ha ↦ (mem_defTermRelStr_edges_iff T X _).2 <| by
        have hed : a.map (fun i ↦ freeTermQuot T X ⟨m i, h_arg i⟩) ∈
            (freeTermRelStr T X).edges := by
          have hfun : (fun i ↦ evalVal (syntacticFreeAlg T X).obj
              (syntacticFreeUnit T X) (m i) (ht.op_arg i)) =
              fun i ↦ freeTermQuot T X ⟨m i, h_arg i⟩ := funext heq_arg
          rw [← hfun]
          exact ht.op_edges ha
        have hcomp : a.map (fun i ↦ freeTermQuot T X ⟨m i, h_arg i⟩) =
            (a.map fun i ↦ ⟨m i, h_arg i⟩).map (freeTermQuot T X) :=
          (RelEdge.map_comp _ _ _).symm
        rw [hcomp, mem_freeTermRelStr_edges_map_quot_iff] at hed
        exact (RelEdge.map_comp (Subtype.val : DefTerm T X → Term T.signature X) _ a) ▸ hed⟩
    have hop_def : DefDerivable T X (.op σ m) := defDerivable_op_of_relHom σ g
    refine ⟨hop_def, ?_⟩
    rw [evalVal_op (syntacticFreeAlg T X).obj (syntacticFreeUnit T X) σ m ht]
    let vals_hom : (T.signature.arity σ).obj ⟶ (freeTermHornModel T X).obj :=
      ⟨fun i ↦ evalVal (syntacticFreeAlg T X).obj
        (syntacticFreeUnit T X) (m i) (ht.op_arg i), ht.op_edges⟩
    have hg : vals_hom = g ≫ freeTermQuotHom T X := by
      ext i; exact heq_arg i
    have hval_eq : ((syntacticFreeAlg T X).obj.interp σ).hom vals_hom =
        freeTermQuot T X ⟨.op σ m, hop_def⟩ := by
      have h1 : ((syntacticFreeAlg T X).obj.interp σ).hom vals_hom =
          ((freeTermAlg T X).interp σ).hom (g ≫ freeTermQuotHom T X) :=
        congrArg ((freeTermAlg T X).interp σ).hom hg
      exact h1.trans ((freeTermQuot_op_eq T X σ g).symm.trans
        (congrArg (freeTermQuot T X) (Subtype.ext rfl)))
    exact hval_eq

/-- Every term defined under `syntacticFreeUnit T X` in `syntacticFreeAlg T X` is derivably
defined in `X` (`L:complete`). -/
theorem defDerivable_of_evalDefined_syntacticFreeUnit {T : RelAlgTheory H κ} {X : RelStr sig}
    {t : Term T.signature X}
    (ht : EvalDefined (syntacticFreeAlg T X).obj (syntacticFreeUnit T X) t) :
    DefDerivable T X t :=
  (eval_syntacticFreeUnit_of_evalDefined ht).choose

/-- Value of `evalVal (syntacticFreeAlg T X).obj (syntacticFreeUnit T X) t ht` (`L:complete`). -/
@[simp, grind =] theorem evalVal_syntacticFreeUnit {T : RelAlgTheory H κ} {X : RelStr sig}
    {t : Term T.signature X}
    (ht : EvalDefined (syntacticFreeAlg T X).obj (syntacticFreeUnit T X) t)
    (h : DefDerivable T X t := defDerivable_of_evalDefined_syntacticFreeUnit ht) :
    evalVal (syntacticFreeAlg T X).obj (syntacticFreeUnit T X) t ht =
      freeTermQuot T X ⟨t, h⟩ :=
  (eval_syntacticFreeUnit_of_evalDefined ht).choose_spec.trans
    (congrArg (freeTermQuot T X) (Subtype.ext rfl))

/-- Soundness and completeness (`P:complete`): `X ⊢ e` is derivable iff every
`A : Variety T` semantically satisfies `e` at all valuations `X ⟶ A`. -/
theorem relDerivable_iff_forall_variety_satisfies {T : RelAlgTheory H κ} (X : RelStr sig)
    (e : RelEdge sig (Term T.signature X)) :
    RelDerivable T X e ↔ ∀ A : Variety T, A.obj.SatisfiesJudgment X e := by
  refine ⟨fun h A ↦ (AlgSigma.satisfiesJudgment_iff_forall_satisfiesJudgmentAt _ _ _).2
      (fun v ↦ h.sound A v), fun hall ↦ ?_⟩
  have hsat := (AlgSigma.satisfiesJudgment_iff_forall_satisfiesJudgmentAt _ _ _).1
    (hall (syntacticFreeAlg T X)) (syntacticFreeUnit T X)
  have hdef : ∀ i, EvalDefined (syntacticFreeAlg T X).obj (syntacticFreeUnit T X) (e.args i) :=
    hsat.evalDefined
  have hedge := hsat.mem_edges hdef
  have h_arg (i : Fin (sig.arity e.rel)) : DefDerivable T X (e.args i) :=
    defDerivable_of_evalDefined_syntacticFreeUnit (hdef i)
  let e₀ : RelEdge sig (DefTerm T X) := ⟨e.rel, fun i ↦ ⟨e.args i, h_arg i⟩⟩
  have hargs_eq : (fun i ↦ freeTermQuot T X (e₀.args i)) =
      fun i ↦ evalVal (syntacticFreeAlg T X).obj (syntacticFreeUnit T X) (e.args i) (hdef i) :=
    funext fun i ↦ (evalVal_syntacticFreeUnit (hdef i) (h_arg i)).symm
  have he₀ : e₀.map (freeTermQuot T X) ∈ (freeTermRelStr T X).edges := by
    have hmap : e₀.map (freeTermQuot T X) =
        ⟨e.rel, fun i ↦
          evalVal (syntacticFreeAlg T X).obj (syntacticFreeUnit T X) (e.args i) (hdef i)⟩ :=
      RelEdge.mk_eq_mk_iff.2 hargs_eq
    change e₀.map (freeTermQuot T X) ∈ (freeTermRelStr T X).edges
    rw [hmap]
    exact hedge
  exact (mem_freeTermRelStr_edges_map_quot_iff T X e₀).1 he₀

/-- Soundness and completeness for definedness judgments: `X ⊢ t↓` is derivable iff `t` evaluates
to a defined element in every `A : Variety T` under every valuation `v : X ⟶ A`. -/
theorem defDerivable_iff_forall_variety_evalDefined {T : RelAlgTheory H κ} (X : RelStr sig)
    (t : Term T.signature X) :
    DefDerivable T X t ↔
      ∀ (A : Variety T) (v : X ⟶ A.obj.carrier.obj), EvalDefined A.obj v t :=
  ⟨fun h A v ↦ h.sound A v,
   fun hall ↦ defDerivable_of_evalDefined_syntacticFreeUnit
     (hall (syntacticFreeAlg T X) (syntacticFreeUnit T X))⟩

private def cutContextValHom {T : RelAlgTheory H κ} {X : RelStr sig}
    {E : Set (RelEdge sig X)}
    (hE : ∀ ⦃a : RelEdge sig X⦄, a ∈ E → RelDerivable T X (a.map Term.var))
    (A : Variety T) (v : X ⟶ A.obj.carrier.obj) :
    (⟨X.carrier, E⟩ : RelStr sig) ⟶ A.obj.carrier.obj :=
  ⟨v, fun a ha ↦ by
    have hsat := (hE ha).sound A v
    have hmap : a.map v = ⟨(a.map Term.var).rel, fun i ↦
        evalVal A.obj v ((a.map Term.var).args i) (hsat.evalDefined i)⟩ :=
      RelEdge.mk_eq_mk_iff.2 (funext fun i ↦
        (evalVal_var A.obj v (a.args i) (hsat.evalDefined i)).symm)
    rw [hmap]
    exact hsat.mem_edges⟩

/-- Context cut admissibility (`R:relational-logic`): if `X ⊢ a` is derivable for every `a ∈ E` and
`⟨X.carrier, E⟩ ⊢ e` is derivable, then `X ⊢ e` is derivable. -/
theorem RelDerivable.cut_context {T : RelAlgTheory H κ} {X : RelStr sig}
    (E : Set (RelEdge sig X))
    (hE : ∀ ⦃a : RelEdge sig X⦄, a ∈ E → RelDerivable T X (a.map Term.var))
    {e : RelEdge sig (Term T.signature X)} (he : RelDerivable T ⟨X.carrier, E⟩ e) :
    RelDerivable T X e := by
  rw [relDerivable_iff_forall_variety_satisfies]
  intro A
  rw [AlgSigma.satisfiesJudgment_iff_forall_satisfiesJudgmentAt]
  intro v
  have hsat := he.sound A (cutContextValHom hE A v)
  exact (AlgSigma.satisfiesJudgmentAt_def _ _ _).2 ⟨hsat.evalDefined, hsat.mem_edges⟩

/-- Context extension cut admissibility: cutting additional variable edges `E` into `X`. -/
theorem RelDerivable.cut_context_union {T : RelAlgTheory H κ} {X : RelStr sig}
    (E : Set (RelEdge sig X))
    (hE : ∀ ⦃a : RelEdge sig X⦄, a ∈ E → RelDerivable T X (a.map Term.var))
    {e : RelEdge sig (Term T.signature X)}
    (he : RelDerivable T ⟨X.carrier, X.edges ∪ E⟩ e) :
    RelDerivable T X e :=
  RelDerivable.cut_context (X.edges ∪ E)
    (fun _ ha ↦ Or.elim ha (fun h ↦ RelDerivable.ctx h) (fun h ↦ hE h)) he

/-- Definedness cut admissibility over an arbitrary variable-edge context `E`. -/
theorem DefDerivable.cut_context {T : RelAlgTheory H κ} {X : RelStr sig}
    (E : Set (RelEdge sig X))
    (hE : ∀ ⦃a : RelEdge sig X⦄, a ∈ E → RelDerivable T X (a.map Term.var))
    {t : Term T.signature X} (ht : DefDerivable T ⟨X.carrier, E⟩ t) :
    DefDerivable T X t := by
  rw [defDerivable_iff_forall_variety_evalDefined]
  intro A v
  exact ht.sound A (cutContextValHom hE A v)

/-- Definedness cut admissibility for extending `X` by additional variable edges `E`. -/
theorem DefDerivable.cut_context_union {T : RelAlgTheory H κ} {X : RelStr sig}
    (E : Set (RelEdge sig X))
    (hE : ∀ ⦃a : RelEdge sig X⦄, a ∈ E → RelDerivable T X (a.map Term.var))
    {t : Term T.signature X} (ht : DefDerivable T ⟨X.carrier, X.edges ∪ E⟩ t) :
    DefDerivable T X t :=
  DefDerivable.cut_context (X.edges ∪ E)
    (fun _ ha ↦ Or.elim ha (fun h ↦ RelDerivable.ctx h) (fun h ↦ hE h)) ht

/-- Cut admissibility across the Horn reflection `X ⟶ hornReflectObj H X` for arbitrary term edges
(`R:relational-logic`): derivability over `Refl(X)` descends along `hornReflection H X`. -/
theorem RelDerivable.cut_hornReflection_subst {T : RelAlgTheory H κ} {X : RelStr sig}
    {e : RelEdge sig (Term T.signature X)}
    (h : RelDerivable T (hornReflectObj H X).obj
      (e.map (Term.subst (Term.var ∘ hornReflection H X)))) :
    RelDerivable T X e := by
  rw [relDerivable_iff_forall_variety_satisfies]
  intro A
  rw [AlgSigma.satisfiesJudgment_iff_forall_satisfiesJudgmentAt]
  intro v
  let v' : (hornReflectObj H X).obj ⟶ A.obj.carrier.obj := (hornReflectLift H v).hom
  have hv' : ∀ x : X, v' (hornReflection H X x) = v x := fun _ ↦ rfl
  have hτ : ∀ x : X, EvalDefined A.obj v' ((Term.var ∘ hornReflection H X) x) :=
    fun x ↦ evalDefined_var A.obj v' _
  have hτ_eq : (fun x : X ↦
      evalVal A.obj v' ((Term.var ∘ hornReflection H X) x) (hτ x)) = v :=
    funext fun x ↦ (evalVal_var A.obj v' _ (hτ x)).trans (hv' x)
  have hsat' := h.sound A v'
  have hdef' : ∀ i, EvalDefined A.obj v' ((e.args i).subst (Term.var ∘ hornReflection H X)) :=
    hsat'.evalDefined
  have hedge' := hsat'.mem_edges hdef'
  have hdef : ∀ i, EvalDefined A.obj v (e.args i) := fun i ↦ by
    have hsi := (evalDefined_subst_iff A.obj v' (Term.var ∘ hornReflection H X) hτ
      (e.args i)).1 (hdef' i)
    rwa [hτ_eq] at hsi
  refine (AlgSigma.satisfiesJudgmentAt_def _ _ _).2 ⟨hdef, ?_⟩
  let e₀ : RelEdge sig (Term T.signature X) := e
  have hdef2 : ∀ i, EvalDefined A.obj
      (fun x : X ↦ evalVal A.obj v' ((Term.var ∘ hornReflection H X) x) (hτ x))
      (e₀.args i) := fun i ↦ hτ_eq ▸ hdef i
  have hm := (mem_edges_evalVal_subst_iff A.obj v' (Term.var ∘ hornReflection H X) hτ
    e₀.rel e₀.args hdef' hdef2).1 hedge'
  have hval_eq : (fun i ↦ evalVal A.obj v (e₀.args i) (hdef i)) =
      fun i ↦ evalVal A.obj
        (fun x : X ↦ evalVal A.obj v' ((Term.var ∘ hornReflection H X) x) (hτ x))
        (e₀.args i) (hdef2 i) :=
    funext fun i ↦ evalVal_congr_env hτ_eq.symm (e₀.args i) (hdef i) (hdef2 i)
  have hmap : (⟨e.rel, fun i ↦ evalVal A.obj v (e.args i) (hdef i)⟩ : RelEdge sig A) =
      ⟨e.rel, fun i ↦ evalVal A.obj
        (fun x : X ↦ evalVal A.obj v' ((Term.var ∘ hornReflection H X) x) (hτ x))
        (e.args i) (hdef2 i)⟩ :=
    RelEdge.mk_eq_mk_iff.2 hval_eq
  rw [hmap]
  exact hm

/-- Definedness cut admissibility across `hornReflection H X`. -/
theorem DefDerivable.cut_hornReflection_subst {T : RelAlgTheory H κ} {X : RelStr sig}
    {t : Term T.signature X}
    (h : DefDerivable T (hornReflectObj H X).obj
      (t.subst (Term.var ∘ hornReflection H X))) :
    DefDerivable T X t := by
  rw [defDerivable_iff_forall_variety_evalDefined]
  intro A v
  let v' : (hornReflectObj H X).obj ⟶ A.obj.carrier.obj := (hornReflectLift H v).hom
  have hτ : ∀ x : X, EvalDefined A.obj v' (Term.var (hornReflection H X x)) :=
    fun x ↦ evalDefined_var A.obj v' _
  have hτ_eq : (fun x : X ↦ evalVal A.obj v' ((Term.var ∘ hornReflection H X) x) (hτ x)) = v :=
    funext fun x ↦ evalVal_var A.obj v' _ (hτ x)
  have hdef := (evalDefined_subst_iff A.obj v' (Term.var ∘ hornReflection H X) hτ t).1
    (h.sound A v')
  rwa [hτ_eq] at hdef

/-- Cut admissibility across `hornReflection H X` for base context edges `e₀ : RelEdge sig X`. -/
theorem RelDerivable.cut_hornReflection {T : RelAlgTheory H κ} {X : RelStr sig}
    {e₀ : RelEdge sig X}
    (h : RelDerivable T (hornReflectObj H X).obj
      ((e₀.map (hornReflection H X)).map Term.var)) :
    RelDerivable T X (e₀.map Term.var) := by
  refine RelDerivable.cut_hornReflection_subst (T := T) ?_
  have hmap : (e₀.map (Term.var (S₀ := T.signature))).map
        (Term.subst (S₀ := T.signature) (Term.var ∘ hornReflection H X)) =
      (e₀.map (hornReflection H X)).map Term.var := by
    rw [RelEdge.map_comp, RelEdge.map_comp]
    exact RelEdge.map_congr fun i ↦ Term.subst_var _ (e₀.args i)
  exact hmap ▸ h

/-- Every edge `e₀` entailed by `X.edges` under `H` is derivable in `RelDerivable T X`. -/
theorem RelDerivable.cut_hornEntails {T : RelAlgTheory H κ} {X : RelStr sig}
    {e₀ : RelEdge sig X} (h : HornEntails H X.edges (.rel e₀)) :
    RelDerivable T X (e₀.map Term.var) := by
  refine RelDerivable.cut_hornReflection ?_
  exact RelDerivable.ctx ((mem_hornReflectStr_edges_map_mk_iff H X e₀).2 h)

/-- Semantic cut admissibility over an arbitrary set of term-edge hypotheses `Φ`
(`R:relational-logic`): if `X ⊢ p` is derivable for every `p ∈ Φ` and every algebra in `Variety T`
satisfying all judgments in `Φ` also satisfies `e`, then `X ⊢ e` is derivable. -/
theorem RelDerivable.cut_of_forall_variety_satisfies {T : RelAlgTheory H κ} {X : RelStr sig}
    (Φ : Set (RelEdge sig (Term T.signature X)))
    (hΦ : ∀ ⦃p⦄, p ∈ Φ → RelDerivable T X p)
    {e : RelEdge sig (Term T.signature X)}
    (hent : ∀ (A : Variety T) (v : X ⟶ A.obj.carrier.obj),
      (∀ ⦃p⦄, p ∈ Φ → A.obj.SatisfiesJudgmentAt v p) → A.obj.SatisfiesJudgmentAt v e) :
    RelDerivable T X e := by
  rw [relDerivable_iff_forall_variety_satisfies]
  intro A
  rw [AlgSigma.satisfiesJudgment_iff_forall_satisfiesJudgmentAt]
  intro v
  exact hent A v fun _ hp ↦ (hΦ hp).sound A v

end CompletenessAndCut

end Papers.arxiv_2107_03880
end

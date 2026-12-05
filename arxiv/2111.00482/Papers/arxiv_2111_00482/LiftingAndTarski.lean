module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó, "On
   Small Types in Univalent Foundations", arXiv:2111.00482 (v5),
   https://arxiv.org/abs/2111.00482, DOI: https://doi.org/10.46298/lmcs-19(2:8)2023. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00482.LargenessOfPosets

/-!
# Small Sup-Lattice Duality, Lifting, and Tarski's Theorem (`arXiv:2111.00482v5`, §5 & §5.1)

This module formalizes the Section 5 preamble ("Maximal Points and Fixed Points") and Section 5.1
("A Predicative Counterexample") of Tom de Jong and Martín Hötzel Escardó, *On Small Types in
Univalent Foundations* (`arXiv:2111.00482v5`):

- Predicative duality for small sup-lattices: every $\mathcal{V}$-small
  $\mathcal{V}$-sup-lattice constructively has all $\mathcal{V}$-infima (`HasAllInfima`,
  `supLattice_inf_of_smallPoset`, `supLattice_hasAllInfima_of_smallPoset`,
  `supLattice_hasAllInfima_of_isSmallPoset`), even though predicatively there are no nontrivial
  examples (`LargenessOfPosets.exists_nontrivial_small_supLattice_iff_omegaNotNotResizing`).
- The lifting $\mathcal{L}_{\mathcal{V}}(P_{\mathcal{U}}) :\equiv
  \Sigma_{Q : \Omega_{\mathcal{V}}} (Q \to P_{\mathcal{U}}) : \mathcal{V}^+ \sqcup \mathcal{U}$
  of a proposition $P_{\mathcal{U}} : \Omega_{\mathcal{U}}$ with respect to a universe
  $\mathcal{V}$, as a locally $\mathcal{V}$-small $\mathcal{V}$-sup-lattice embedded in
  $\Omega_{\mathcal{V}}$.
- Boundary examples $\mathcal{L}_{\mathcal{V}}(\mathsf{0}_{\mathcal{U}}) \simeq \mathsf{1}$ and
  $\mathcal{L}_{\mathcal{V}}(\mathsf{1}_{\mathcal{U}}) \simeq \Omega_{\mathcal{V}}$.
- Characterization of maximal and greatest elements of $\mathcal{L}_{\mathcal{V}}(P_{\mathcal{U}})$:
  a maximal element $Q$ is automatically greatest and equivalent to $P_{\mathcal{U}}$, so
  $\mathcal{L}_{\mathcal{V}}(P_{\mathcal{U}})$ has a maximal element if and only if
  $P_{\mathcal{U}}$ is $\mathcal{V}$-small.
- $\mathcal{L}_{\mathcal{V}}(P_{\mathcal{U}})$ has all $\mathcal{V}$-infima if and only if
  $P_{\mathcal{U}}$ is $\mathcal{V}$-small.
- Tarski's greatest fixed point theorem
  $\mathrm{Tarski's\text{-}Theorem}_{\mathcal{V},\mathcal{U},\mathcal{T}}$: the single-universe
  version $\mathrm{Tarski's\text{-}Theorem}_{\mathcal{U},\mathcal{U},\mathcal{U}}$ holds
  constructively and predicatively, while the large version
  $\mathrm{Tarski's\text{-}Theorem}_{\mathcal{V},\mathcal{V}^+,\mathcal{V}}$
  (`TarskiGreatestFixpointPrinciple.{v, v + 1, v}`) is refuted in `OrdinalSuprema.lean`, and
  `Lifting` gives a predicative sup-lattice counterexample whose maximal/greatest elements,
  greatest fixed point of `id`, and $\mathcal{V}$-infima hold if and only if $P_{\mathcal{U}}$
  is $\mathcal{V}$-small.

## Main declarations

- `Papers.arxiv_2111_00482.HasAllInfima`
- `Papers.arxiv_2111_00482.supLattice_inf_of_smallPoset`
- `Papers.arxiv_2111_00482.supLattice_hasAllInfima_of_smallPoset`
- `Papers.arxiv_2111_00482.supLattice_hasAllInfima_of_isSmallPoset`
- `Papers.arxiv_2111_00482.Lifting`
- `Papers.arxiv_2111_00482.Lifting.fst_isHoTTEmbedding`
- `Papers.arxiv_2111_00482.Lifting.supLattice`
- `Papers.arxiv_2111_00482.Lifting.locallySmallOrder`
- `Papers.arxiv_2111_00482.liftingFalseEquivPUnit`
- `Papers.arxiv_2111_00482.liftingTrueEquivOmega`
- `Papers.arxiv_2111_00482.IsMaximalEl`
- `Papers.arxiv_2111_00482.IsGreatestEl`
- `Papers.arxiv_2111_00482.lifting_equiv_of_isMaximalEl`
- `Papers.arxiv_2111_00482.lifting_isGreatestEl_of_isMaximalEl`
- `Papers.arxiv_2111_00482.lifting_isGreatestEl_of_equiv`
- `Papers.arxiv_2111_00482.lifting_hasMaximalEl_iff_small`
- `Papers.arxiv_2111_00482.liftingInfOfSmallType`
- `Papers.arxiv_2111_00482.lifting_hasAllInfima_iff_small`
- `Papers.arxiv_2111_00482.IsGreatestFixpoint`
- `Papers.arxiv_2111_00482.lifting_id_hasGreatestFixpoint_iff_small`
- `Papers.arxiv_2111_00482.TarskiGreatestFixpointPrinciple`
- `Papers.arxiv_2111_00482.tarskiGreatestFixpointPrinciple_same_universe`

## Source correspondence

- Section 5 preamble (duality theorem for $\mathcal{V}$-small $\mathcal{V}$-sup-lattices, and
  generalized Tarski's fixed point theorem
  $\mathrm{Tarski's\text{-}Theorem}_{\mathcal{V},\mathcal{U},\mathcal{T}}$): `HasAllInfima`,
  `supLattice_inf_of_smallPoset`, `supLattice_hasAllInfima_of_smallPoset`,
  `supLattice_hasAllInfima_of_isSmallPoset`, `IsGreatestFixpoint`,
  `TarskiGreatestFixpointPrinciple`, `tarskiGreatestFixpointPrinciple_same_universe`.
- Section 5.1 (Def 5.1, Exs 5.2 on $\mathsf{0}_{\mathcal{U}}$ and $\mathsf{1}_{\mathcal{U}}$,
  Lem 5.3, Cor 5.4 on $\mathcal{V}$-infima, and `id`-fixed point characterization): `Lifting`,
  `Lifting.fst_isHoTTEmbedding`, `Lifting.supLattice`,
  `Lifting.locallySmallOrder`, `liftingFalseEquivPUnit`, `liftingTrueEquivOmega`, `IsMaximalEl`,
  `IsGreatestEl`, `lifting_equiv_of_isMaximalEl`, `lifting_isGreatestEl_of_isMaximalEl`,
  `lifting_isGreatestEl_of_equiv`, `liftingGreatestOfSmallType`, `lifting_hasMaximalEl_iff_small`,
  `liftingInfOfSmallType`, `lifting_hasAllInfima_iff_small`,
  `lifting_id_hasGreatestFixpoint_iff_small`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_00482

universe v u t

/-! ### Section 5 Preamble: Duality for $\mathcal{V}$-Small $\mathcal{V}$-Sup-Lattices -/

/-- A poset $X$ has all $\mathcal{V}$-infima if every family $\alpha : I \to X$ with
$I : \mathcal{V}$ has a greatest lower bound in $X$. -/
def HasAllInfima (X : Type u) [PartialOrder X] : Prop :=
  ∀ {I : Type v} (α : I → X), ∃ g : X, IsGLB (Set.range α) g

/-- Constructive duality theorem for $\mathcal{V}$-small $\mathcal{V}$-sup-lattices: every
$\mathcal{V}$-small $\mathcal{V}$-sup-lattice constructively has all $\mathcal{V}$-infima by
taking the supremum of all lower bounds in the small carrier `sp.smallCarrier.1`, using the
$\mathcal{V}$-valued order relation `sp.locallySmall.rel`. -/
def supLattice_inf_of_smallPoset {X : Type u} [PartialOrder X]
    (sl : SupLattice.{v, u} X) (sp : SmallPoset.{v, u} X)
    {I : Type v} (α : I → X) :
    { g : X // IsGLB (Set.range α) g } :=
  let LowerBds : Type v :=
    Σ y : sp.smallCarrier.1, ∀ i : I, sp.locallySmall.rel (sp.smallCarrier.2 y) (α i)
  let s := sl.sup (fun p : LowerBds ↦ sp.smallCarrier.2 p.1)
  ⟨s.1,
    ⟨by
      rintro _ ⟨i, rfl⟩
      refine s.2.2 ?_
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      exact ((sp.locallySmall.equiv (sp.smallCarrier.2 y) (α i)).symm (hy i)).down,
     fun u hu ↦ by
      let y : sp.smallCarrier.1 := sp.smallCarrier.2.symm u
      have hyEq : sp.smallCarrier.2 y = u := sp.smallCarrier.2.apply_symm_apply u
      have hy : ∀ i : I, sp.locallySmall.rel (sp.smallCarrier.2 y) (α i) := fun i ↦
        sp.locallySmall.equiv (sp.smallCarrier.2 y) (α i)
          ⟨(le_of_eq hyEq).trans (hu ⟨i, rfl⟩)⟩
      exact (le_of_eq hyEq.symm).trans (s.2.1 ⟨⟨y, hy⟩, rfl⟩)⟩⟩

/-- Propositional duality theorem: every $\mathcal{V}$-small $\mathcal{V}$-sup-lattice has all
$\mathcal{V}$-infima. -/
theorem supLattice_hasAllInfima_of_smallPoset {X : Type u} [PartialOrder X]
    (sl : SupLattice.{v, u} X) (sp : SmallPoset.{v, u} X) :
    HasAllInfima.{v, u} X :=
  fun {_} α ↦
    let g := supLattice_inf_of_smallPoset sl sp α
    ⟨g.1, g.2⟩

/-- Propositional duality theorem: every $\mathcal{V}$-sup-lattice satisfying `IsSmallPoset` has
all $\mathcal{V}$-infima. -/
theorem supLattice_hasAllInfima_of_isSmallPoset {X : Type u} [PartialOrder X]
    (sl : SupLattice.{v, u} X) (hsp : IsSmallPoset.{v, u} X) :
    HasAllInfima.{v, u} X := by
  obtain ⟨sp⟩ := (nonempty_smallPoset_iff_isSmallPoset X).mpr hsp
  exact supLattice_hasAllInfima_of_smallPoset sl sp

/-! ### Section 5.1: Lifting of a Proposition $\mathcal{L}_{\mathcal{V}}(P_{\mathcal{U}})$ -/

/-- Lifting of a proposition $P : \Omega_{\mathcal{U}}$ with respect to a universe $\mathcal{V}$,
defined as $\mathcal{L}_{\mathcal{V}}(P) :\equiv \Sigma_{Q : \Omega_{\mathcal{V}}} (Q \to P)$,
living in universe $\mathcal{V}^+ \sqcup \mathcal{U}$. -/
def Lifting (P : Omega.{u}) : Type (max (v + 1) u) :=
  Σ Q : Omega.{v}, Q.Carrier → P.Carrier

namespace Lifting

/-- Extensionality for elements of $\mathcal{L}_{\mathcal{V}}(P)$: two elements are equal when
their underlying propositions in $\Omega_{\mathcal{V}}$ are equal. -/
@[ext]
lemma ext {P : Omega.{u}} {a b : Lifting.{v, u} P} (h : a.1 = b.1) : a = b := by
  rcases a with ⟨Q₁, f₁⟩
  rcases b with ⟨Q₂, f₂⟩
  cases h
  exact congrArg (Sigma.mk Q₁) (Subsingleton.elim f₁ f₂)

/-- The first projection $\mathrm{pr}_1 : \mathcal{L}_{\mathcal{V}}(P) \to \Omega_{\mathcal{V}}$
is a HoTT embedding. -/
theorem fst_isHoTTEmbedding (P : Omega.{u}) :
    IsHoTTEmbedding (Sigma.fst : Lifting.{v, u} P → Omega.{v}) := by
  rw [isHoTTEmbedding_iff_subsingleton_fiber]
  intro Q
  refine ⟨fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ ↦ ?_⟩
  have ha : a₁ = a₂ := Lifting.ext (h₁.trans h₂.symm)
  cases ha
  exact congrArg (Subtype.mk a₁) (Subsingleton.elim h₁ h₂)

/-- Partial order on $\mathcal{L}_{\mathcal{V}}(P)$ inherited from implication on
$\Omega_{\mathcal{V}}$. -/
instance instPartialOrder (P : Omega.{u}) : PartialOrder (Lifting.{v, u} P) where
  le a b := a.1 ≤ b.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := Lifting.ext (le_antisymm h₁ h₂)

/-- Characterization of the partial order on $\mathcal{L}_{\mathcal{V}}(P)$ via implication on
underlying propositions. -/
lemma le_def {P : Omega.{u}} {a b : Lifting.{v, u} P} :
    (a ≤ b) ↔ (a.1.Holds → b.1.Holds) :=
  Iff.rfl

/-- Construct an element of $\mathcal{L}_{\mathcal{V}}(P)$ from a proposition
$Q : \Omega_{\mathcal{V}}$ whose truth implies `P.Holds`. -/
def mkOfImp {P : Omega.{u}} (Q : Omega.{v}) (h : Q.Holds → P.Holds) : Lifting.{v, u} P :=
  ⟨Q, fun q ↦ ⟨⟨h q.down.down⟩⟩⟩

/-- The least element $\mathsf{0}_{\mathcal{V}}$ of $\mathcal{L}_{\mathcal{V}}(P)$. -/
def bot (P : Omega.{u}) : Lifting.{v, u} P :=
  mkOfImp Omega.false (fun h ↦ False.elim (Omega.holds_false.mp h))

/-- The element `Lifting.bot P` is the least element of $\mathcal{L}_{\mathcal{V}}(P)$. -/
lemma bot_le {P : Omega.{u}} (a : Lifting.{v, u} P) : bot P ≤ a :=
  fun h ↦ False.elim (Omega.holds_false.mp h)

/-- $\mathcal{L}_{\mathcal{V}}(P)$ is closed under $\mathcal{V}$-suprema, making it a
$\mathcal{V}$-sup-lattice. -/
def supLattice (P : Omega.{u}) : SupLattice.{v, max (v + 1) u} (Lifting.{v, u} P) where
  sup {I} α :=
    let s : Lifting.{v, u} P :=
      mkOfImp (Omega.iSup fun i ↦ (α i).1) fun h ↦ by
        obtain ⟨i, hi⟩ := (Omega.holds_iSup _).mp h
        exact ((α i).2 ⟨⟨hi⟩⟩).down.down
    ⟨s,
      ⟨by
        rintro _ ⟨i, rfl⟩
        intro hi
        exact (Omega.holds_iSup _).mpr ⟨i, hi⟩,
       fun u hu hs ↦ by
        obtain ⟨i, hi⟩ := (Omega.holds_iSup _).mp hs
        exact hu ⟨i, rfl⟩ hi⟩⟩

/-- $\mathcal{L}_{\mathcal{V}}(P)$ has a locally $\mathcal{V}$-small order inherited from
$\Omega_{\mathcal{V}}$. -/
def locallySmallOrder (P : Omega.{u}) :
    LocallySmallOrder.{v, max (v + 1) u} (Lifting.{v, u} P) where
  rel a b := a.1.Carrier → b.1.Carrier
  subsingleton _ _ := inferInstance
  equiv _ _ :=
    equivOfSubsingleton
      (fun h x ↦ ⟨⟨h.down x.down.down⟩⟩)
      (fun f ↦ ⟨fun h ↦ (f ⟨⟨h⟩⟩).down.down⟩)

end Lifting

/-- Lifting the false proposition $\mathsf{0}_{\mathcal{U}}$ yields a contractible type
equivalent to $\mathsf{1}$. -/
def liftingFalseEquivPUnit : Lifting.{v, u} Omega.false ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := Lifting.bot Omega.false
  left_inv a := by
    apply Lifting.ext
    apply Omega.ext
    simp only [Lifting.bot, Lifting.mkOfImp, Omega.holds_false, false_iff]
    intro ha
    exact Omega.holds_false.mp (a.2 ⟨⟨ha⟩⟩).down.down
  right_inv _ := rfl

/-- Lifting the true proposition $\mathsf{1}_{\mathcal{U}}$ is equivalent to
$\Omega_{\mathcal{V}}$. -/
def liftingTrueEquivOmega : Lifting.{v, u} Omega.true ≃ Omega.{v} where
  toFun a := a.1
  invFun Q := Lifting.mkOfImp Q (fun _ ↦ Omega.holds_true.mpr trivial)
  left_inv _ := Lifting.ext rfl
  right_inv _ := rfl

/-! ### Maximal Elements, Greatest Elements, and Infima of $\mathcal{L}_{\mathcal{V}}(P)$ -/

/-- An element $m$ of a poset $X$ is maximal if every $x \sqsupseteq m$ equals $m$. -/
def IsMaximalEl {X : Type u} [PartialOrder X] (m : X) : Prop :=
  ∀ x : X, m ≤ x → m = x

/-- An element $g$ of a poset $X$ is greatest if $x \sqsubseteq g$ for every $x : X$. -/
def IsGreatestEl {X : Type u} [PartialOrder X] (g : X) : Prop :=
  ∀ x : X, x ≤ g

/-- Every greatest element of a poset is maximal. -/
lemma IsGreatestEl.isMaximalEl {X : Type u} [PartialOrder X] {g : X} (hg : IsGreatestEl g) :
    IsMaximalEl g :=
  fun x hgx ↦ le_antisymm hgx (hg x)

/-- If $m : \mathcal{L}_{\mathcal{V}}(P)$ is maximal, then its underlying proposition
$m.1 : \Omega_{\mathcal{V}}$ is constructively equivalent to $P$. -/
def lifting_equiv_of_isMaximalEl {P : Omega.{u}} {m : Lifting.{v, u} P} (hm : IsMaximalEl m) :
    m.1.Carrier ≃ P.Carrier :=
  equivOfSubsingleton m.2 fun hp ↦ by
    let topEl : Lifting.{v, u} P := Lifting.mkOfImp Omega.true (fun _ ↦ hp.down.down)
    have hLe : m ≤ topEl := fun _ ↦ Omega.holds_true.mpr trivial
    have hEq : m = topEl := hm topEl hLe
    have h1 : m.1 = Omega.true := congrArg Sigma.fst hEq
    exact ⟨⟨(Omega.eq_true_iff m.1).mp h1⟩⟩

/-- Every maximal element of $\mathcal{L}_{\mathcal{V}}(P)$ is in fact the greatest element. -/
theorem lifting_isGreatestEl_of_isMaximalEl {P : Omega.{u}} {m : Lifting.{v, u} P}
    (hm : IsMaximalEl m) : IsGreatestEl m := by
  intro x hx
  have hP : P.Carrier := x.2 ⟨⟨hx⟩⟩
  exact ((lifting_equiv_of_isMaximalEl hm).symm hP).down.down

/-- If $\mathcal{L}_{\mathcal{V}}(P)$ has a maximal element, then $P.\mathrm{Carrier}$ is
$\mathcal{V}$-small (constructive witness). -/
def smallType_of_lifting_isMaximalEl {P : Omega.{u}} {m : Lifting.{v, u} P}
    (hm : IsMaximalEl m) : SmallType.{v, u} P.Carrier :=
  ⟨m.1.Carrier, lifting_equiv_of_isMaximalEl hm⟩

/-- Conversely, if $P.\mathrm{Carrier}$ is equivalent to $Q.\mathrm{Carrier}$ for some
$Q : \Omega_{\mathcal{V}}$, then $Q$ yields the greatest element of
$\mathcal{L}_{\mathcal{V}}(P)$. -/
theorem lifting_isGreatestEl_of_equiv {P : Omega.{u}} {Q : Omega.{v}}
    (e : Q.Carrier ≃ P.Carrier) :
    IsGreatestEl (X := Lifting.{v, u} P) ⟨Q, e⟩ := by
  intro x hx
  exact (e.symm (x.2 ⟨⟨hx⟩⟩)).down.down

/-- Given a $\mathcal{V}$-smallness witness for $P.\mathrm{Carrier}$, constructively produce the
greatest element of $\mathcal{L}_{\mathcal{V}}(P)$. -/
def liftingGreatestOfSmallType {P : Omega.{u}} (w : SmallType.{v, u} P.Carrier) :
    { g : Lifting.{v, u} P // IsGreatestEl g } :=
  have : Subsingleton w.1 := w.2.subsingleton
  let Q : Omega.{v} := Omega.ofType w.1
  let e : Q.Carrier ≃ P.Carrier :=
    equivOfSubsingleton
      (fun q ↦
        have hP : P.Holds := by
          obtain ⟨y⟩ := (Omega.holds_ofType w.1).mp q.down.down
          exact (w.2 y).down.down
        ⟨⟨hP⟩⟩)
      (fun p ↦ ⟨⟨(Omega.holds_ofType w.1).mpr ⟨w.2.symm p⟩⟩⟩)
  ⟨⟨Q, e⟩, lifting_isGreatestEl_of_equiv e⟩

/-- The lifting poset $\mathcal{L}_{\mathcal{V}}(P)$ has a maximal element if and only if
$P.\mathrm{Carrier}$ is $\mathcal{V}$-small. -/
theorem lifting_hasMaximalEl_iff_small (P : Omega.{u}) :
    (∃ m : Lifting.{v, u} P, IsMaximalEl m) ↔ Small.{v} P.Carrier := by
  rw [← nonempty_smallType_iff_small]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨smallType_of_lifting_isMaximalEl hm⟩
  · rintro ⟨w⟩
    let g := liftingGreatestOfSmallType w
    exact ⟨g.1, g.2.isMaximalEl⟩

/-- Constructive derivation of all $\mathcal{V}$-infima in $\mathcal{L}_{\mathcal{V}}(P)$ from a
$\mathcal{V}$-smallness witness for $P.\mathrm{Carrier}$. -/
def liftingInfOfSmallType {P : Omega.{u}} (w : SmallType.{v, u} P.Carrier)
    {I : Type v} (α : I → Lifting.{v, u} P) :
    { g : Lifting.{v, u} P // IsGLB (Set.range α) g } :=
  let gTop := liftingGreatestOfSmallType w
  let Q : Omega.{v} := Omega.and gTop.1.1 (Omega.iInf fun i ↦ (α i).1)
  let g : Lifting.{v, u} P :=
    Lifting.mkOfImp Q fun hq ↦ by
      have hTop : gTop.1.1.Holds := ((Omega.holds_and _ _).mp hq).1
      exact (gTop.1.2 ⟨⟨hTop⟩⟩).down.down
  ⟨g,
    ⟨by
      rintro _ ⟨i, rfl⟩
      intro hg
      exact (Omega.holds_iInf _).mp ((Omega.holds_and _ _).mp hg).2 i,
     fun lb hlb hlbHolds ↦
      (Omega.holds_and _ _).mpr
        ⟨gTop.2 lb hlbHolds, (Omega.holds_iInf _).mpr fun i ↦ hlb ⟨i, rfl⟩ hlbHolds⟩⟩⟩

/-- The $\mathcal{V}$-sup-lattice $\mathcal{L}_{\mathcal{V}}(P)$ has all $\mathcal{V}$-infima
if and only if $P.\mathrm{Carrier}$ is $\mathcal{V}$-small. -/
theorem lifting_hasAllInfima_iff_small (P : Omega.{u}) :
    HasAllInfima.{v, max (v + 1) u} (Lifting.{v, u} P) ↔ Small.{v} P.Carrier := by
  constructor
  · intro hInf
    obtain ⟨g, hg⟩ := hInf (I := PEmpty.{v + 1}) PEmpty.elim
    have hGreatest : IsGreatestEl g := by
      intro x
      exact hg.2 (by rintro _ ⟨i, _⟩; exact PEmpty.elim i)
    exact (lifting_hasMaximalEl_iff_small P).mp ⟨g, hGreatest.isMaximalEl⟩
  · intro hSmall I α
    obtain ⟨w⟩ := (nonempty_smallType_iff_small P.Carrier).mpr hSmall
    exact ⟨(liftingInfOfSmallType w α).1, (liftingInfOfSmallType w α).2⟩

/-! ### Tarski's Greatest Fixed Point Theorem and Lifting Fixed Points -/

/-- An element $a$ of a poset $X$ is the greatest fixed point of $f : X \to X$ if $f(a) = a$ and
every fixed point $x$ of $f$ satisfies $x \sqsubseteq a$. -/
def IsGreatestFixpoint {X : Type u} [PartialOrder X] (f : X → X) (a : X) : Prop :=
  f a = a ∧ ∀ x : X, f x = x → x ≤ a

/-- The identity map on $\mathcal{L}_{\mathcal{V}}(P)$ has a greatest fixed point if and only if
$P.\mathrm{Carrier}$ is $\mathcal{V}$-small. -/
theorem lifting_id_hasGreatestFixpoint_iff_small (P : Omega.{u}) :
    (∃ g : Lifting.{v, u} P, IsGreatestFixpoint id g) ↔ Small.{v} P.Carrier := by
  constructor
  · rintro ⟨g, _, hg⟩
    have hGreatest : IsGreatestEl g := fun x ↦ hg x rfl
    exact (lifting_hasMaximalEl_iff_small P).mp ⟨g, hGreatest.isMaximalEl⟩
  · intro h
    obtain ⟨m, hm⟩ := (lifting_hasMaximalEl_iff_small P).mpr h
    exact ⟨m, rfl, fun x _ ↦ lifting_isGreatestEl_of_isMaximalEl hm x⟩

/-- $\mathrm{Tarski's\text{-}Theorem}_{\mathcal{V},\mathcal{U},\mathcal{T}}$: every monotone
endofunction on a $\mathcal{V}$-sup-lattice with carrier in universe $\mathcal{U}$ and order
taking values in universe $\mathcal{T}$ has a greatest fixed point. -/
def TarskiGreatestFixpointPrinciple : Prop :=
  ∀ (X : Type u) [PartialOrder X],
    SupLattice.{v, u} X → LocallySmallOrder.{t, u} X →
    ∀ (f : X → X), Monotone f → ∃ a : X, IsGreatestFixpoint f a

/-- For a single universe $\mathcal{U}$, Tarski's greatest fixed point theorem
$\mathrm{Tarski's\text{-}Theorem}_{\mathcal{U},\mathcal{U},\mathcal{U}}$ holds constructively
and predicatively by taking the supremum of all post-fixed points $x \sqsubseteq f(x)$. -/
theorem tarskiGreatestFixpointPrinciple_same_universe :
    TarskiGreatestFixpointPrinciple.{u, u, u} := by
  intro X _ sl ls f hf
  let PostFix : Type u := Σ x : X, ls.rel x (f x)
  let s := sl.sup (fun p : PostFix ↦ p.1)
  have hsLe : s.1 ≤ f s.1 := by
    refine s.2.2 ?_
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hxLe : x ≤ f x := ((ls.equiv x (f x)).symm hx).down
    exact hxLe.trans (hf (s.2.1 ⟨⟨x, hx⟩, rfl⟩))
  have hfLe : f s.1 ≤ s.1 := by
    have hPost : ls.rel (f s.1) (f (f s.1)) := ls.equiv (f s.1) (f (f s.1)) ⟨hf hsLe⟩
    exact s.2.1 ⟨⟨f s.1, hPost⟩, rfl⟩
  refine ⟨s.1, le_antisymm hfLe hsLe, fun x hx ↦ ?_⟩
  have hPost : ls.rel x (f x) := ls.equiv x (f x) ⟨le_of_eq hx.symm⟩
  exact s.2.1 ⟨⟨x, hPost⟩, rfl⟩

end Papers.arxiv_2111_00482

end

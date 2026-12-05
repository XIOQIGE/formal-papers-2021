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

public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2111_00482.UnivalenceAndRetracts

/-!
# $\delta_{\mathcal{V}}$-Complete Posets, Nontriviality, and Positivity
(`arXiv:2111.00482v5`, Sections 4.1–4.2)

This module formalizes Sections 4.1 and 4.2 ("$\delta_{\mathcal{V}}$-complete Posets" and
"Nontrivial and Positive Posets") of Tom de Jong and Martín Hötzel Escardó, *On Small Types in
Univalent Foundations* (`arXiv:2111.00482v5`), keeping every proof strictly constructive:

- The auxiliary family $\delta_{x,y,P} : \mathsf{1} + P \to X$ and $\delta_{\mathcal{V}}$-complete
  posets `DeltaComplete` (unique suprema via Mathlib's `IsLUB`), together with the classical
  observation that excluded middle makes every poset $\delta_{\mathcal{V}}$-complete.
- Core constructive examples of $\delta_{\mathcal{V}}$-complete posets: $\mathcal{V}$-sup-lattices
  (`SupLattice`), the proposition universes $\Omega_{\mathcal{V}}$ and
  $\Omega_{\lnot\lnot,\mathcal{V}}$, $\mathcal{V}$-powersets (`Powerset`),
  $\mathcal{V}$-bounded complete posets (`BoundedComplete`), and $\mathcal{V}$-dcpos (`DCPO`).
- Nontrivial posets (`NontrivialPoset`), the weak-excluded-middle obstruction for $\mathsf{2}$
  (`Bool`), and the excluded-middle obstruction showing why $\delta_{x,y,P}$ suprema on
  nontrivial posets only yield $\lnot\lnot P$.
- The constructively stronger strictly-below relation (`StrictlyBelow`), its examples on
  $\Omega_{\mathcal{V}}$ and $\mathcal{P}_{\mathcal{V}}(X)$, its transitivity properties,
  equivalence with Johnstone's positivity in $\mathcal{V}$-sup-lattices, positive elements and
  positive posets (`IsPositiveElement`, `PositivePoset`), and its relationship to compactness and
  the way-below relation (`WayBelow`, `IsCompact`) in $\mathcal{V}$-dcpos.

## Main declarations

- `Papers.arxiv_2111_00482.deltaFamily`
- `Papers.arxiv_2111_00482.DeltaComplete`
- `Papers.arxiv_2111_00482.deltaComplete_of_excludedMiddle`
- `Papers.arxiv_2111_00482.SupLattice`
- `Papers.arxiv_2111_00482.Powerset`
- `Papers.arxiv_2111_00482.BoundedComplete`
- `Papers.arxiv_2111_00482.IsDirectedFamily`
- `Papers.arxiv_2111_00482.DCPO`
- `Papers.arxiv_2111_00482.NontrivialPoset`
- `Papers.arxiv_2111_00482.weakExcludedMiddle_of_bool_deltaComplete`
- `Papers.arxiv_2111_00482.excludedMiddleOmega_of_omega_deltaSup_implies`
- `Papers.arxiv_2111_00482.StrictlyBelow`
- `Papers.arxiv_2111_00482.IsPositiveElement`
- `Papers.arxiv_2111_00482.PositivePoset`
- `Papers.arxiv_2111_00482.WayBelow`
- `Papers.arxiv_2111_00482.IsCompact`
- `Papers.arxiv_2111_00482.strictlyBelow_of_le_ne_of_isCompact`
- `Papers.arxiv_2111_00482.Omega.true_isCompact`
- `Papers.arxiv_2111_00482.Omega.isPositiveElement_true_via_isCompact`

## Source correspondence

- Section 4.1 (Def 4.1, Rem 4.2, Exs 4.3): `deltaFamily`, `DeltaComplete`,
  `deltaComplete_of_excludedMiddle`, `SupLattice`, `Omega.supLattice`, `OmegaNotNot.supLattice`,
  `Powerset`, `Powerset.supLattice`, `BoundedComplete`, `IsDirectedFamily`, `DCPO`.
- Section 4.2 (Def 4.4, Lem 4.5, Prop 4.6, Prop 4.7, Def 4.8, Exs 4.9, Prop 4.10, Lem 4.11,
  Prop 4.12, Def 4.13 (Positivity), Exs 4.14, Def 4.15 (Way-below relation and compactness),
  Prop 4.16): `NontrivialPoset`, `not_of_deltaSup_eq_left`,
  `not_not_of_deltaSup_eq_right`, `weakExcludedMiddle_of_bool_deltaComplete`,
  `excludedMiddleOmega_of_omega_deltaSup_implies`, `StrictlyBelow`, `Omega.strictlyBelow_iff`,
  `Powerset.strictlyBelow_of_exists_mem_not_mem`,
  `Powerset.exists_mem_not_mem_of_strictlyBelow_of_decidable`, `StrictlyBelow.ne`,
  `excludedMiddleOmega_of_omega_le_ne_implies_strictlyBelow`,
  `StrictlyBelow.of_le_of_strictlyBelow`, `StrictlyBelow.of_strictlyBelow_of_le`,
  `SupLattice.bot_strictlyBelow_iff_forall_sup`, `IsPositiveElement`, `PositivePoset`,
  `WayBelow`, `IsCompact`, `strictlyBelow_of_le_ne_of_isCompact`,
  `isPositiveElement_iff_ne_bot_of_isCompact`, `Omega.true_isCompact`,
  `Omega.isPositiveElement_true_via_isCompact`.

## Formalization notes

- Examples 4.14(ii) (`fscd-lmcs.tex:1609`) omits repeating `: \mathcal{V}` on $X$ from
  Examples 4.9(ii) (`fscd-lmcs.tex:1459`); `Powerset.positive_iff` scopes `{X : Type v}`
  predicatively so the existential witness lives in $\Omega_{\mathcal{V}}$, while
  `Powerset.strictlyBelow_of_exists_mem_not_mem` covers `{X : Type u}`.
-/

@[expose] public section

namespace Papers.arxiv_2111_00482

universe v u w

/-! ### Section 4.1: $\delta_{\mathcal{V}}$-Complete Posets -/

/-- The family $\delta_{x,y,P} : \mathsf{1}_{\mathcal{V}} + P \to X$ sending $\mathrm{inl}(\star)$
to $x$ and $\mathrm{inr}(p)$ to $y$. -/
def deltaFamily {X : Type u} (x y : X) (P : Type v) : PUnit.{v + 1} ⊕ P → X
  | Sum.inl _ => x
  | Sum.inr _ => y

@[simp]
lemma deltaFamily_inl {X : Type u} (x y : X) (P : Type v) (u : PUnit.{v + 1}) :
    deltaFamily x y P (Sum.inl u) = x :=
  rfl

@[simp]
lemma deltaFamily_inr {X : Type u} (x y : X) (P : Type v) (p : P) :
    deltaFamily x y P (Sum.inr p) = y :=
  rfl

private theorem subsingleton_isLUB {X : Type u} [PartialOrder X] (S : Set X) :
    Subsingleton { s : X // IsLUB S s } :=
  ⟨fun a b ↦ Subtype.ext (le_antisymm (a.2.2 b.2.1) (b.2.2 a.2.1))⟩

/-- A poset $(X, \sqsubseteq)$ is $\delta_{\mathcal{V}}$-complete if for every $x \sqsubseteq y$ in
$X$ and every subsingleton type $P : \mathcal{V}$, the family $\delta_{x,y,P}$ has a supremum
$\bigvee \delta_{x,y,P}$ in $X$. -/
structure DeltaComplete (X : Type u) [PartialOrder X] : Type (max u (v + 1)) where
  /-- Supremum $\bigvee \delta_{x,y,P}$ for $x \sqsubseteq y$ and subsingleton $P : \mathcal{V}$. -/
  deltaSup :
    ∀ {x y : X}, x ≤ y → ∀ (P : Type v) [Subsingleton P],
      { s : X // IsLUB (Set.range (deltaFamily x y P)) s }

/-- `DeltaComplete X` is a subsingleton, since suprema in a poset are unique. -/
instance instSubsingletonDeltaComplete {X : Type u} [PartialOrder X] :
    Subsingleton (DeltaComplete.{v, u} X) where
  allEq a b := by
    cases a with
    | mk fa =>
      cases b with
      | mk fb =>
        congr 1
        funext x y hxy P _
        exact (subsingleton_isLUB _).allEq (fa hxy P) (fb hxy P)

/-- Lower bound $x \sqsubseteq \bigvee \delta_{x,y,P}$. -/
theorem le_deltaSup_left {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) (P : Type v) [Subsingleton P] :
    x ≤ (dc.deltaSup hxy P).1 :=
  (dc.deltaSup hxy P).2.1 ⟨Sum.inl PUnit.unit, rfl⟩

/-- If $p : P$, then $y \sqsubseteq \bigvee \delta_{x,y,P}$. -/
theorem le_deltaSup_right {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) (P : Type v) [Subsingleton P] (p : P) :
    y ≤ (dc.deltaSup hxy P).1 :=
  (dc.deltaSup hxy P).2.1 ⟨Sum.inr p, rfl⟩

/-- Universal property of $\bigvee \delta_{x,y,P}$: it lies below any upper bound $u$ satisfying
$x \sqsubseteq u$ and $P \to y \sqsubseteq u$. -/
theorem deltaSup_le {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y u : X} (hxy : x ≤ y) (P : Type v) [Subsingleton P]
    (hx : x ≤ u) (hy : P → y ≤ u) :
    (dc.deltaSup hxy P).1 ≤ u := by
  refine (dc.deltaSup hxy P).2.2 ?_
  rintro _ ⟨i, rfl⟩
  cases i with
  | inl _ => exact hx
  | inr p => exact hy p

/-- Upper bound $\bigvee \delta_{x,y,P} \sqsubseteq y$. -/
theorem deltaSup_le_right {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) (P : Type v) [Subsingleton P] :
    (dc.deltaSup hxy P).1 ≤ y :=
  deltaSup_le dc hxy P hxy fun _ ↦ le_rfl

/-- If $P$ is empty, then $\bigvee \delta_{x,y,P} = x$. -/
theorem deltaSup_eq_left_of_isEmpty {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) (P : Type v) [Subsingleton P] (hP : ¬ Nonempty P) :
    (dc.deltaSup hxy P).1 = x :=
  le_antisymm
    (deltaSup_le dc hxy P le_rfl fun p ↦ False.elim (hP ⟨p⟩))
    (le_deltaSup_left dc hxy P)

/-- If $P$ is inhabited, then $\bigvee \delta_{x,y,P} = y$. -/
theorem deltaSup_eq_right_of_nonempty {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) (P : Type v) [Subsingleton P] (hP : Nonempty P) :
    (dc.deltaSup hxy P).1 = y :=
  le_antisymm
    (deltaSup_le_right dc hxy P)
    (let ⟨p⟩ := hP; le_deltaSup_right dc hxy P p)

/-- Monotonicity of $\bigvee \delta_{x,y,P}$ in its first argument $x$. -/
theorem deltaSup_mono_left {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x₁ x₂ y : X} (hx : x₁ ≤ x₂) (h₂ : x₂ ≤ y) (P : Type v) [Subsingleton P] :
    (dc.deltaSup (hx.trans h₂) P).1 ≤ (dc.deltaSup h₂ P).1 :=
  deltaSup_le dc (hx.trans h₂) P
    (hx.trans (le_deltaSup_left dc h₂ P))
    (fun p ↦ le_deltaSup_right dc h₂ P p)

/-- Monotonicity of $\bigvee \delta_{x,y,P}$ in its second argument $y$. -/
theorem deltaSup_mono_right {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y₁ y₂ : X} (h₁ : x ≤ y₁) (hy : y₁ ≤ y₂) (P : Type v) [Subsingleton P] :
    (dc.deltaSup h₁ P).1 ≤ (dc.deltaSup (h₁.trans hy) P).1 :=
  deltaSup_le dc h₁ P
    (le_deltaSup_left dc (h₁.trans hy) P)
    (fun p ↦ hy.trans (le_deltaSup_right dc (h₁.trans hy) P p))

/-- Logically equivalent subsingletons $P, Q : \mathcal{V}$ determine the same supremum
$\bigvee \delta_{x,y,P} = \bigvee \delta_{x,y,Q}$. -/
theorem deltaSup_congr_iff {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    {x y : X} (hxy : x ≤ y) {P Q : Type v} [Subsingleton P] [Subsingleton Q]
    (hPQ : Nonempty P ↔ Nonempty Q) :
    (dc.deltaSup hxy P).1 = (dc.deltaSup hxy Q).1 := by
  apply le_antisymm
  · refine deltaSup_le dc hxy P (le_deltaSup_left dc hxy Q) fun p ↦ ?_
    obtain ⟨q⟩ := hPQ.mp ⟨p⟩
    exact le_deltaSup_right dc hxy Q q
  · refine deltaSup_le dc hxy Q (le_deltaSup_left dc hxy P) fun q ↦ ?_
    obtain ⟨p⟩ := hPQ.mpr ⟨q⟩
    exact le_deltaSup_right dc hxy P p

/-- For a decidable proposition $P : \mathcal{V}$, the family $\delta_{x,y,P}$ constructively has
a supremum in any poset. -/
def deltaSupOfDecidable {X : Type u} [PartialOrder X] {x y : X} (hxy : x ≤ y)
    (P : Type v) (d : P ⊕ (P → PEmpty.{v + 1})) :
    { s : X // IsLUB (Set.range (deltaFamily x y P)) s } :=
  match d with
  | Sum.inl p =>
    ⟨y,
      ⟨by rintro _ ⟨i, rfl⟩; cases i with | inl _ => exact hxy | inr _ => exact le_rfl,
       fun _ hu ↦ hu ⟨Sum.inr p, rfl⟩⟩⟩
  | Sum.inr np =>
    ⟨x,
      ⟨by
        rintro _ ⟨i, rfl⟩
        cases i with
        | inl _ => exact le_rfl
        | inr p => exact PEmpty.elim (np p),
       fun _ hu ↦ hu ⟨Sum.inl PUnit.unit, rfl⟩⟩⟩

/-- If excluded middle holds in $\mathcal{V}$, then every poset (in any universe) is
$\delta_{\mathcal{V}}$-complete. -/
def deltaComplete_of_excludedMiddle (em : ExcludedMiddleType.{v})
    (X : Type u) [PartialOrder X] : DeltaComplete.{v, u} X where
  deltaSup hxy P _ := deltaSupOfDecidable hxy P (em P)

/-! #### Examples 4.3: Sup-lattices, $\Omega_{\mathcal{V}}$, Powersets, Bounded-Complete, DCPOs -/

/-- A $\mathcal{V}$-sup-lattice: a poset equipped with suprema for all families $I \to X$ indexed by
types $I : \mathcal{V}$. -/
structure SupLattice (X : Type u) [PartialOrder X] : Type (max u (v + 1)) where
  /-- Supremum $\bigvee_{i : I} \alpha(i)$ for every $I : \mathcal{V}$ and $\alpha : I \to X$. -/
  sup : ∀ {I : Type v} (α : I → X), { s : X // IsLUB (Set.range α) s }

/-- `SupLattice X` is a subsingleton, since suprema in a poset are unique. -/
instance instSubsingletonSupLattice {X : Type u} [PartialOrder X] :
    Subsingleton (SupLattice.{v, u} X) where
  allEq a b := by
    cases a with
    | mk fa =>
      cases b with
      | mk fb =>
        congr 1
        funext I α
        exact (subsingleton_isLUB _).allEq (fa α) (fb α)

namespace SupLattice

/-- The least element $\bot = \bigvee (\mathsf{0}_{\mathcal{V}} \to X)$ of a
$\mathcal{V}$-sup-lattice. -/
def bot {X : Type u} [PartialOrder X] (sl : SupLattice.{v, u} X) : X :=
  (sl.sup (PEmpty.elim : PEmpty.{v + 1} → X)).1

/-- $\bot \sqsubseteq x$ for every element $x$ of a $\mathcal{V}$-sup-lattice. -/
theorem bot_le {X : Type u} [PartialOrder X] (sl : SupLattice.{v, u} X) (x : X) :
    sl.bot ≤ x := by
  refine (sl.sup (PEmpty.elim : PEmpty.{v + 1} → X)).2.2 ?_
  rintro _ ⟨i, rfl⟩
  exact PEmpty.elim i

/-- Each term $\alpha(i)$ lies below $\bigvee \alpha$. -/
theorem le_sup {X : Type u} [PartialOrder X] (sl : SupLattice.{v, u} X)
    {I : Type v} (α : I → X) (i : I) :
    α i ≤ (sl.sup α).1 :=
  (sl.sup α).2.1 ⟨i, rfl⟩

/-- $\bigvee \alpha \sqsubseteq u$ whenever $\alpha(i) \sqsubseteq u$ for all $i : I$. -/
theorem sup_le {X : Type u} [PartialOrder X] (sl : SupLattice.{v, u} X)
    {I : Type v} {α : I → X} {u : X} (h : ∀ i : I, α i ≤ u) :
    (sl.sup α).1 ≤ u := by
  refine (sl.sup α).2.2 ?_
  rintro _ ⟨i, rfl⟩
  exact h i

/-- Every $\mathcal{V}$-sup-lattice is $\delta_{\mathcal{V}}$-complete. -/
def toDeltaComplete {X : Type u} [PartialOrder X] (sl : SupLattice.{v, u} X) :
    DeltaComplete.{v, u} X where
  deltaSup _ P _ := sl.sup (deltaFamily _ _ P)

end SupLattice

/-- $\Omega_{\mathcal{V}}$ is a $\mathcal{V}$-sup-lattice with existential suprema. -/
def Omega.supLattice : SupLattice.{v, v + 1} Omega.{v} where
  sup α :=
    ⟨Omega.iSup α,
      ⟨by
        rintro _ ⟨i, rfl⟩ h
        exact (Omega.holds_iSup α).mpr ⟨i, h⟩,
       fun u hu h ↦ by
        obtain ⟨i, hi⟩ := (Omega.holds_iSup α).mp h
        exact hu ⟨i, rfl⟩ hi⟩⟩

/-- $\Omega_{\mathcal{V}}$ is $\delta_{\mathcal{V}}$-complete. -/
def Omega.deltaComplete : DeltaComplete.{v, v + 1} Omega.{v} :=
  Omega.supLattice.toDeltaComplete

@[simp]
lemma Omega.supLattice_bot : Omega.supLattice.{v}.bot = Omega.false :=
  le_antisymm (Omega.supLattice.bot_le Omega.false) bot_le

/-- Explicit formula for $\bigvee \delta_{Q,R,P}$ in $\Omega_{\mathcal{V}}$:
$(\bigvee \delta_{Q,R,P})$ holds iff $Q \vee (R \wedge P)$. -/
lemma Omega.holds_deltaSup_iff {Q R : Omega.{v}} (hQR : Q ≤ R) (P : Type v) [Subsingleton P] :
    ((Omega.deltaComplete.deltaSup hQR P).1).Holds ↔ Q.Holds ∨ (R.Holds ∧ Nonempty P) := by
  change (Omega.iSup (deltaFamily Q R P)).Holds ↔ _
  rw [Omega.holds_iSup]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | inl _ => exact Or.inl hi
    | inr p => exact Or.inr ⟨hi, ⟨p⟩⟩
  · rintro (hq | ⟨hr, ⟨p⟩⟩)
    · exact ⟨Sum.inl PUnit.unit, hq⟩
    · exact ⟨Sum.inr p, hr⟩

/-- In $\Omega_{\mathcal{V}}$, $\bigvee \delta_{Q,R,P} = Q \vee (R \times P)$. -/
theorem Omega.deltaSup_eq {Q R : Omega.{v}} (hQR : Q ≤ R) (P : Omega.{v}) :
    (Omega.deltaComplete.deltaSup hQR P.Carrier).1 = Omega.or Q (Omega.and R P) := by
  apply Omega.ext
  rw [Omega.holds_deltaSup_iff, Omega.holds_or, Omega.holds_and, Omega.nonempty_carrier_iff]

/-- The poset $\Omega_{\lnot\lnot,\mathcal{V}}$ of $\lnot\lnot$-stable propositions in
$\mathcal{V}$ is a $\mathcal{V}$-sup-lattice with suprema $\lnot\lnot \exists_{i : I} \alpha(i)$. -/
def OmegaNotNot.supLattice : SupLattice.{v, v + 1} OmegaNotNot.{v} where
  sup α :=
    ⟨OmegaNotNot.iSup α,
      ⟨by
        rintro _ ⟨i, rfl⟩ h
        exact (OmegaNotNot.holds_iSup α).mpr fun hn ↦ hn ⟨i, h⟩,
       fun u hu h ↦
        u.2 fun hnu ↦ ((OmegaNotNot.holds_iSup α).mp h) fun ⟨i, hi⟩ ↦ hnu (hu ⟨i, rfl⟩ hi)⟩⟩

/-- $\Omega_{\lnot\lnot,\mathcal{V}}$ is $\delta_{\mathcal{V}}$-complete. -/
def OmegaNotNot.deltaComplete : DeltaComplete.{v, v + 1} OmegaNotNot.{v} :=
  OmegaNotNot.supLattice.toDeltaComplete

@[simp]
lemma OmegaNotNot.supLattice_bot : OmegaNotNot.supLattice.{v}.bot = OmegaNotNot.false :=
  le_antisymm (OmegaNotNot.supLattice.bot_le OmegaNotNot.false) bot_le

/-- The $\mathcal{V}$-powerset $\mathcal{P}_{\mathcal{V}}(X) :\equiv X \to \Omega_{\mathcal{V}}$
of a type $X : \mathcal{U}$. -/
def Powerset (X : Type u) : Type (max u (v + 1)) :=
  X → Omega.{v}

namespace Powerset

/-- Subset inclusion ordering $A \sqsubseteq B$ on $\mathcal{P}_{\mathcal{V}}(X)$. -/
instance instPartialOrder {X : Type u} : PartialOrder (Powerset.{v, u} X) where
  le A B := ∀ x : X, A x ≤ B x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := funext fun x ↦ le_antisymm (h₁ x) (h₂ x)

/-- Characterization of subset inclusion $A \sqsubseteq B$ in terms of elementwise membership. -/
lemma le_def {X : Type u} {A B : Powerset.{v, u} X} :
    (A ≤ B) ↔ ∀ x : X, (A x).Holds → (B x).Holds :=
  Iff.rfl

/-- Extensionality for $\mathcal{P}_{\mathcal{V}}(X)$: two subsets are equal if they have the
same elements. -/
@[ext]
lemma ext {X : Type u} {A B : Powerset.{v, u} X}
    (h : ∀ x : X, (A x).Holds ↔ (B x).Holds) : A = B :=
  funext fun x ↦ Omega.ext (h x)

/-- The empty subset $\emptyset : \mathcal{P}_{\mathcal{V}}(X)$, given by
$x \mapsto \mathsf{0}_{\mathcal{V}}$. -/
def empty {X : Type u} : Powerset.{v, u} X :=
  fun _ ↦ Omega.false

/-- The full subset of $X$, given by $x \mapsto \mathsf{1}_{\mathcal{V}}$. -/
def univ {X : Type u} : Powerset.{v, u} X :=
  fun _ ↦ Omega.true

/-- Bounded-order structure on $\mathcal{P}_{\mathcal{V}}(X)$ with least element $\emptyset$
and greatest element $X$. -/
instance instBoundedOrder {X : Type u} : BoundedOrder (Powerset.{v, u} X) where
  top := univ
  le_top _ _ _ := Omega.holds_true.mpr trivial
  bot := empty
  bot_le _ _ h := False.elim (Omega.holds_false.mp h)

@[simp]
lemma bot_eq_empty {X : Type u} : (⊥ : Powerset.{v, u} X) = empty :=
  rfl

/-- Union $\bigcup_{i : I} \alpha(i)$ of a $\mathcal{V}$-indexed family of subsets in
$\mathcal{P}_{\mathcal{V}}(X)$. -/
def iSup {X : Type u} {I : Type v} (α : I → Powerset.{v, u} X) : Powerset.{v, u} X :=
  fun x ↦ Omega.iSup fun i ↦ α i x

@[simp]
lemma holds_iSup {X : Type u} {I : Type v} (α : I → Powerset.{v, u} X) (x : X) :
    (iSup α x).Holds ↔ ∃ i : I, (α i x).Holds :=
  Omega.holds_iSup _

/-- $\mathcal{P}_{\mathcal{V}}(X)$ is a $\mathcal{V}$-sup-lattice. -/
def supLattice {X : Type u} : SupLattice.{v, max u (v + 1)} (Powerset.{v, u} X) where
  sup α :=
    ⟨iSup α,
      ⟨by
        rintro _ ⟨i, rfl⟩ x h
        exact (holds_iSup α x).mpr ⟨i, h⟩,
       fun U hU x h ↦ by
        obtain ⟨i, hi⟩ := (holds_iSup α x).mp h
        exact hU ⟨i, rfl⟩ x hi⟩⟩

/-- $\mathcal{P}_{\mathcal{V}}(X)$ is $\delta_{\mathcal{V}}$-complete. -/
def deltaComplete {X : Type u} : DeltaComplete.{v, max u (v + 1)} (Powerset.{v, u} X) :=
  supLattice.toDeltaComplete

@[simp]
lemma supLattice_bot {X : Type u} : (supLattice.{v, u} (X := X)).bot = empty :=
  le_antisymm (supLattice.bot_le empty) bot_le

/-- Pointwise membership characterization of $\bigvee \delta_{A,B,P}$ in
$\mathcal{P}_{\mathcal{V}}(X)$. -/
lemma holds_deltaSup_iff {X : Type u} {A B : Powerset.{v, u} X} (hAB : A ≤ B)
    (P : Type v) [Subsingleton P] (x : X) :
    ((deltaComplete.deltaSup hAB P).1 x).Holds ↔ (A x).Holds ∨ ((B x).Holds ∧ Nonempty P) := by
  change (iSup (deltaFamily A B P) x).Holds ↔ _
  rw [holds_iSup]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | inl _ => exact Or.inl hi
    | inr p => exact Or.inr ⟨hi, ⟨p⟩⟩
  · rintro (ha | ⟨hb, ⟨p⟩⟩)
    · exact ⟨Sum.inl PUnit.unit, ha⟩
    · exact ⟨Sum.inr p, hb⟩

end Powerset

/-- A family $\alpha : I \to X$ is bounded if there exists $b : X$ with $\alpha(i) \sqsubseteq b$
for all $i : I$. -/
def IsBoundedFamily {X : Type u} [PartialOrder X] {I : Type v} (α : I → X) : Prop :=
  ∃ b : X, ∀ i : I, α i ≤ b

/-- A $\mathcal{V}$-bounded complete poset: a poset having suprema for all bounded families
$I \to X$ with $I : \mathcal{V}$. -/
structure BoundedComplete (X : Type u) [PartialOrder X] : Type (max u (v + 1)) where
  /-- Supremum of any bounded $\mathcal{V}$-indexed family. -/
  bdSup : ∀ {I : Type v} (α : I → X), IsBoundedFamily α → { s : X // IsLUB (Set.range α) s }

/-- `BoundedComplete X` is a subsingleton, since suprema in a poset are unique. -/
instance instSubsingletonBoundedComplete {X : Type u} [PartialOrder X] :
    Subsingleton (BoundedComplete.{v, u} X) where
  allEq a b := by
    cases a with
    | mk fa =>
      cases b with
      | mk fb =>
        congr 1
        funext I α hα
        exact (subsingleton_isLUB _).allEq (fa α hα) (fb α hα)

/-- The family $\delta_{x,y,P}$ is bounded above by $y$ whenever $x \sqsubseteq y$. -/
theorem isBoundedFamily_deltaFamily {X : Type u} [PartialOrder X] {x y : X} (hxy : x ≤ y)
    (P : Type v) : IsBoundedFamily (deltaFamily x y P) :=
  ⟨y, fun i ↦ by cases i with | inl _ => exact hxy | inr _ => exact le_rfl⟩

/-- Every $\mathcal{V}$-bounded complete poset is $\delta_{\mathcal{V}}$-complete. -/
def BoundedComplete.toDeltaComplete {X : Type u} [PartialOrder X]
    (bc : BoundedComplete.{v, u} X) : DeltaComplete.{v, u} X where
  deltaSup hxy P _ := bc.bdSup (deltaFamily _ _ P) (isBoundedFamily_deltaFamily hxy P)

/-- Every $\mathcal{V}$-sup-lattice is $\mathcal{V}$-bounded complete. -/
def SupLattice.toBoundedComplete {X : Type u} [PartialOrder X]
    (sl : SupLattice.{v, u} X) : BoundedComplete.{v, u} X where
  bdSup α _ := sl.sup α

/-- A family $\alpha : I \to X$ is directed if $I$ is inhabited and every pair $i, j : I$ has an
upper bound $k : I$ with $\alpha(i) \sqsubseteq \alpha(k)$ and $\alpha(j) \sqsubseteq \alpha(k)$. -/
def IsDirectedFamily {X : Type u} [PartialOrder X] {I : Type v} (α : I → X) : Prop :=
  Nonempty I ∧ ∀ i j : I, ∃ k : I, α i ≤ α k ∧ α j ≤ α k

/-- A $\mathcal{V}$-directed complete poset ($\mathcal{V}$-dcpo): a poset equipped with suprema
for all directed families $I \to X$ with $I : \mathcal{V}$. -/
structure DCPO (X : Type u) [PartialOrder X] : Type (max u (v + 1)) where
  /-- Directed supremum of any directed $\mathcal{V}$-indexed family. -/
  dirSup : ∀ {I : Type v} (α : I → X), IsDirectedFamily α → { s : X // IsLUB (Set.range α) s }

/-- `DCPO X` is a subsingleton, since directed suprema in a poset are unique. -/
instance instSubsingletonDCPO {X : Type u} [PartialOrder X] :
    Subsingleton (DCPO.{v, u} X) where
  allEq a b := by
    cases a with
    | mk fa =>
      cases b with
      | mk fb =>
        congr 1
        funext I α hα
        exact (subsingleton_isLUB _).allEq (fa α hα) (fb α hα)

/-- The family $\delta_{x,y,P}$ is directed whenever $x \sqsubseteq y$. -/
theorem isDirectedFamily_deltaFamily {X : Type u} [PartialOrder X] {x y : X} (hxy : x ≤ y)
    (P : Type v) : IsDirectedFamily (deltaFamily x y P) := by
  refine ⟨⟨Sum.inl PUnit.unit⟩, fun i j ↦ ?_⟩
  cases i with
  | inl _ =>
    cases j with
    | inl _ => exact ⟨Sum.inl PUnit.unit, le_rfl, le_rfl⟩
    | inr p => exact ⟨Sum.inr p, hxy, le_rfl⟩
  | inr p =>
    cases j with
    | inl _ => exact ⟨Sum.inr p, le_rfl, hxy⟩
    | inr _ => exact ⟨Sum.inr p, le_rfl, le_rfl⟩

/-- Every $\mathcal{V}$-dcpo is $\delta_{\mathcal{V}}$-complete. -/
def DCPO.toDeltaComplete {X : Type u} [PartialOrder X] (D : DCPO.{v, u} X) :
    DeltaComplete.{v, u} X where
  deltaSup hxy P _ := D.dirSup (deltaFamily _ _ P) (isDirectedFamily_deltaFamily hxy P)

/-- Every $\mathcal{V}$-sup-lattice is a $\mathcal{V}$-dcpo. -/
def SupLattice.toDCPO {X : Type u} [PartialOrder X] (sl : SupLattice.{v, u} X) :
    DCPO.{v, u} X where
  dirSup α _ := sl.sup α

/-! ### Section 4.2: Nontrivial and Positive Posets -/

/-- A poset $(X, \sqsubseteq)$ is nontrivial if it is equipped with designated elements
$x, y : X$ satisfying $x \sqsubseteq y$ and $x \neq y$. -/
structure NontrivialPoset (X : Type u) [PartialOrder X] : Type u where
  /-- The lower designated element $x$. -/
  lo : X
  /-- The upper designated element $y$. -/
  hi : X
  /-- Order witness $x \sqsubseteq y$. -/
  le : lo ≤ hi
  /-- Distinctness witness $x \neq y$. -/
  ne : lo ≠ hi

/-- In a nontrivial poset $(X, \sqsubseteq, x, y)$, if $x$ is a supremum of $\delta_{x,y,P}$,
then $\lnot P$ holds. -/
def not_of_isLUB_deltaFamily_eq_left {X : Type u} [PartialOrder X] (np : NontrivialPoset X)
    (P : Type v) {s : X} (hs : IsLUB (Set.range (deltaFamily np.lo np.hi P)) s)
    (heq : np.lo = s) : P → PEmpty.{v + 1} :=
  fun p ↦
    have hhi : np.hi ≤ np.lo := heq ▸ hs.1 ⟨Sum.inr p, rfl⟩
    False.elim (np.ne (le_antisymm np.le hhi))

/-- In a nontrivial $\delta_{\mathcal{V}}$-complete poset, $x = \bigvee \delta_{x,y,P}$ implies
$\lnot P$. -/
def not_of_deltaSup_eq_left {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    (np : NontrivialPoset X) (P : Type v) [Subsingleton P]
    (heq : np.lo = (dc.deltaSup np.le P).1) : P → PEmpty.{v + 1} :=
  not_of_isLUB_deltaFamily_eq_left np P (dc.deltaSup np.le P).2 heq

/-- Propositional form: in a nontrivial $\delta_{\mathcal{V}}$-complete poset,
$x = \bigvee \delta_{x,y,P}$ implies $\lnot\mathrm{Nonempty}\,P$. -/
theorem not_nonempty_of_deltaSup_eq_left {X : Type u} [PartialOrder X]
    (dc : DeltaComplete.{v, u} X) (np : NontrivialPoset X) (P : Type v) [Subsingleton P]
    (heq : np.lo = (dc.deltaSup np.le P).1) : ¬ Nonempty P :=
  fun ⟨p⟩ ↦ PEmpty.elim (not_of_deltaSup_eq_left dc np P heq p)

/-- In a nontrivial poset $(X, \sqsubseteq, x, y)$, if $y$ is a supremum of $\delta_{x,y,P}$,
then $\lnot\lnot P$ holds. -/
def not_not_of_isLUB_deltaFamily_eq_right {X : Type u} [PartialOrder X] (np : NontrivialPoset X)
    (P : Type v) {s : X} (hs : IsLUB (Set.range (deltaFamily np.lo np.hi P)) s)
    (heq : np.hi = s) : (P → PEmpty.{v + 1}) → PEmpty.{v + 1} :=
  fun hnp ↦
    have hsle : s ≤ np.lo := hs.2 <| by
      rintro _ ⟨i, rfl⟩
      cases i with
      | inl _ => exact le_rfl
      | inr p => exact PEmpty.elim (hnp p)
    have hhi : np.hi ≤ np.lo := heq ▸ hsle
    False.elim (np.ne (le_antisymm np.le hhi))

/-- In a nontrivial $\delta_{\mathcal{V}}$-complete poset, $y = \bigvee \delta_{x,y,P}$ implies
$\lnot\lnot P$. -/
def not_not_of_deltaSup_eq_right {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X)
    (np : NontrivialPoset X) (P : Type v) [Subsingleton P]
    (heq : np.hi = (dc.deltaSup np.le P).1) : (P → PEmpty.{v + 1}) → PEmpty.{v + 1} :=
  not_not_of_isLUB_deltaFamily_eq_right np P (dc.deltaSup np.le P).2 heq

/-- Propositional form: in a nontrivial $\delta_{\mathcal{V}}$-complete poset,
$y = \bigvee \delta_{x,y,P}$ implies $\lnot\lnot\mathrm{Nonempty}\,P$. -/
theorem not_not_nonempty_of_deltaSup_eq_right {X : Type u} [PartialOrder X]
    (dc : DeltaComplete.{v, u} X) (np : NontrivialPoset X) (P : Type v) [Subsingleton P]
    (heq : np.hi = (dc.deltaSup np.le P).1) : ¬¬ Nonempty P :=
  fun hnp ↦ PEmpty.elim (not_not_of_deltaSup_eq_right dc np P heq fun p ↦ False.elim (hnp ⟨p⟩))

/-- The two-element poset $\mathsf{2}$ (`Bool`) is nontrivial, witnessed by `false ≤ true`. -/
def boolNontrivialPoset : NontrivialPoset Bool where
  lo := false
  hi := true
  le := Bool.false_le true
  ne := Bool.false_ne_true

/-- If the two-element poset $\mathsf{2}$ (`Bool`) is $\delta_{\mathcal{V}}$-complete, then
weak excluded middle holds in $\mathcal{V}$. -/
def weakExcludedMiddle_of_bool_deltaComplete (dc : DeltaComplete.{v, 0} Bool) :
    WeakExcludedMiddleType.{v} :=
  fun P _ ↦
    match h : (dc.deltaSup boolNontrivialPoset.le P).1 with
    | false => Sum.inl (not_of_deltaSup_eq_left dc boolNontrivialPoset P h.symm)
    | true => Sum.inr (not_not_of_deltaSup_eq_right dc boolNontrivialPoset P h.symm)

/-- If for all $Q \sqsubseteq R$ with $Q \neq R$ in $\Omega_{\mathcal{V}}$, the equality
$R = \bigvee \delta_{Q,R,P}$ implies $P$ for every $P : \Omega_{\mathcal{V}}$, then excluded
middle holds in $\mathcal{V}$. -/
theorem excludedMiddleOmega_of_omega_deltaSup_implies
    (h : ∀ (Q R : Omega.{v}) (hQR : Q ≤ R), Q ≠ R →
      ∀ (P : Omega.{v}), R = (Omega.deltaComplete.deltaSup hQR P.Carrier).1 → P.Holds) :
    ExcludedMiddleOmega.{v} := by
  rw [excludedMiddleOmega_iff_notNotStableOmega]
  intro P hnn
  have hne : Omega.false ≠ P := fun heq ↦ hnn (heq ▸ Omega.holds_false.mp)
  refine h Omega.false P bot_le hne P ?_
  rw [Omega.deltaSup_eq]
  apply Omega.ext
  simp only [Omega.holds_or, Omega.holds_false, Omega.holds_and, false_or, and_self]

/-- In a $\delta_{\mathcal{V}}$-complete poset $(X, \sqsubseteq)$, $x$ is *strictly below* $y$
($x \ll_{\delta} y$) if $x \sqsubseteq y$ and for every $z \sqsupseteq y$ and every
$P : \Omega_{\mathcal{V}}$, the equality $z = \bigvee \delta_{x,z,P}$ implies $P$. -/
def StrictlyBelow {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X) (x y : X) : Prop :=
  ∃ hxy : x ≤ y,
    ∀ (z : X) (hyz : y ≤ z) (P : Omega.{v}),
      z = (dc.deltaSup (hxy.trans hyz) P.Carrier).1 → P.Holds

/-- Equivalent formulation of `StrictlyBelow` quantifying over all subsingleton types
$P : \mathcal{V}$. -/
theorem strictlyBelow_iff_forall_subsingleton {X : Type u} [PartialOrder X]
    (dc : DeltaComplete.{v, u} X) (x y : X) :
    StrictlyBelow dc x y ↔
      ∃ hxy : x ≤ y,
        ∀ (z : X) (hyz : y ≤ z) (P : Type v) [Subsingleton P],
          z = (dc.deltaSup (hxy.trans hyz) P).1 → Nonempty P := by
  constructor
  · rintro ⟨hxy, hsb⟩
    refine ⟨hxy, fun z hyz P _ heq ↦ ?_⟩
    have hcongr :
        (dc.deltaSup (hxy.trans hyz) P).1 =
          (dc.deltaSup (hxy.trans hyz) (Omega.ofType P).Carrier).1 :=
      deltaSup_congr_iff dc (hxy.trans hyz) (by simp)
    exact (Omega.holds_ofType P).mp (hsb z hyz (Omega.ofType P) (heq.trans hcongr))
  · rintro ⟨hxy, hsb⟩
    exact ⟨hxy, fun z hyz P heq ↦ (Omega.nonempty_carrier_iff P).mp (hsb z hyz P.Carrier heq)⟩

/-- If $x$ is strictly below $y$, then $x \sqsubseteq y$. -/
theorem StrictlyBelow.le {X : Type u} [PartialOrder X] {dc : DeltaComplete.{v, u} X}
    {x y : X} (h : StrictlyBelow dc x y) : x ≤ y :=
  h.1

/-- If $x$ is strictly below $y$, then $x \neq y$. -/
theorem StrictlyBelow.ne {X : Type u} [PartialOrder X] {dc : DeltaComplete.{v, u} X}
    {x y : X} (h : StrictlyBelow dc x y) : x ≠ y := by
  intro heq
  have hsup : (dc.deltaSup (h.1.trans le_rfl) Omega.false.Carrier).1 = x :=
    deltaSup_eq_left_of_isEmpty dc _ _ (by simp)
  have hf : Omega.false.Holds := h.2 y le_rfl Omega.false (heq.symm.trans hsup.symm)
  exact Omega.holds_false.mp hf

/-- Under excluded middle in $\mathcal{V}$, $x$ is strictly below $y$ if and only if
$x \sqsubseteq y$ and $x \neq y$. -/
theorem strictlyBelow_iff_le_and_ne_of_excludedMiddleOmega {X : Type u} [PartialOrder X]
    (dc : DeltaComplete.{v, u} X) (em : ExcludedMiddleOmega.{v}) (x y : X) :
    StrictlyBelow dc x y ↔ (x ≤ y ∧ x ≠ y) := by
  constructor
  · intro h
    exact ⟨h.le, h.ne⟩
  · rintro ⟨hxy, hne⟩
    refine ⟨hxy, fun z hyz P heq ↦ ?_⟩
    cases em P with
    | inl hp => exact hp
    | inr hnp =>
      have hsup : (dc.deltaSup (hxy.trans hyz) P.Carrier).1 = x :=
        deltaSup_eq_left_of_isEmpty dc _ _ (fun h ↦ hnp ((Omega.nonempty_carrier_iff P).mp h))
      have hzx : z = x := heq.trans hsup
      exact False.elim (hne (le_antisymm hxy (hyz.trans (le_of_eq hzx))))

/-- For $Q, P : \Omega_{\mathcal{V}}$, $(Q \sqsubseteq P) \wedge (Q \neq P)$ holds if and only
if $\lnot Q \wedge \lnot\lnot P$. -/
theorem Omega.le_and_ne_iff (Q P : Omega.{v}) :
    (Q ≤ P ∧ Q ≠ P) ↔ (¬ Q.Holds ∧ ¬¬ P.Holds) := by
  constructor
  · rintro ⟨hQP, hne⟩
    refine ⟨fun hq ↦ hne (Omega.ext ⟨hQP, fun _ ↦ hq⟩), fun hnp ↦ hne ?_⟩
    exact Omega.ext ⟨fun hq ↦ False.elim (hnp (hQP hq)), fun hp ↦ False.elim (hnp hp)⟩
  · rintro ⟨hnq, hnnp⟩
    exact ⟨fun hq ↦ False.elim (hnq hq), fun heq ↦ hnnp (heq ▸ hnq)⟩

/-- In $\Omega_{\mathcal{V}}$, $\mathsf{0}_{\mathcal{V}} \neq P$ if and only if
$\lnot\lnot P$. -/
theorem Omega.false_ne_iff (P : Omega.{v}) :
    Omega.false ≠ P ↔ ¬¬ P.Holds := by
  have h := Omega.le_and_ne_iff Omega.false P
  have hle : Omega.false ≤ P := bot_le
  simp only [hle, true_and, Omega.holds_false, not_false_eq_true] at h
  exact h

/-- In $\Omega_{\mathcal{V}}$, $Q$ is strictly below $P$ if and only if $\lnot Q \wedge P$. -/
theorem Omega.strictlyBelow_iff (Q P : Omega.{v}) :
    StrictlyBelow Omega.deltaComplete Q P ↔ (¬ Q.Holds ∧ P.Holds) := by
  constructor
  · intro h
    refine ⟨(Omega.le_and_ne_iff Q P).mp ⟨h.le, h.ne⟩ |>.1, ?_⟩
    refine h.2 P le_rfl P ?_
    rw [Omega.deltaSup_eq]
    apply Omega.ext
    simp only [Omega.holds_or, Omega.holds_and, and_self]
    exact ⟨fun hp ↦ Or.inr hp, fun hq ↦ hq.elim (fun hq' ↦ h.le hq') id⟩
  · rintro ⟨hnq, hp⟩
    have hQP : Q ≤ P := fun hq ↦ False.elim (hnq hq)
    refine ⟨hQP, fun R hPR T heq ↦ ?_⟩
    have hR : R.Holds := hPR hp
    rw [Omega.deltaSup_eq] at heq
    have hor : (Omega.or Q (Omega.and R T)).Holds := heq ▸ hR
    rcases (Omega.holds_or Q (Omega.and R T)).mp hor with hq | hrt
    · exact False.elim (hnq hq)
    · exact ((Omega.holds_and R T).mp hrt).2

/-- In $\Omega_{\mathcal{V}}$, $\mathsf{0}_{\mathcal{V}}$ is strictly below $P$ if and only if
$P$ holds. -/
theorem Omega.false_strictlyBelow_iff (P : Omega.{v}) :
    StrictlyBelow Omega.deltaComplete Omega.false P ↔ P.Holds := by
  rw [Omega.strictlyBelow_iff]
  simp only [Omega.holds_false, not_false_eq_true, true_and]

/-- If $(x \sqsubseteq y \wedge x \neq y) \to x \ll_{\delta} y$ holds for all
$x, y : \Omega_{\mathcal{V}}$, then excluded middle holds in $\mathcal{V}$. -/
theorem excludedMiddleOmega_of_omega_le_ne_implies_strictlyBelow
    (h : ∀ x y : Omega.{v}, x ≤ y → x ≠ y → StrictlyBelow Omega.deltaComplete x y) :
    ExcludedMiddleOmega.{v} := by
  rw [excludedMiddleOmega_iff_notNotStableOmega]
  intro P hnn
  have hne : Omega.false ≠ P := (Omega.false_ne_iff P).mpr hnn
  exact (Omega.false_strictlyBelow_iff P).mp (h Omega.false P bot_le hne)

/-- For subsets $A \sqsubseteq B$ in $\mathcal{P}_{\mathcal{V}}(X)$, $A \neq B$ holds if and
only if $\lnot(\forall_{x : X}(x \in B \to x \in A))$. -/
theorem Powerset.le_and_ne_iff {X : Type u} {A B : Powerset.{v, u} X} (hAB : A ≤ B) :
    A ≠ B ↔ ¬ (∀ x : X, (B x).Holds → (A x).Holds) :=
  ⟨fun hne hBA ↦ hne (le_antisymm hAB hBA), fun hnot heq ↦ hnot fun _ hBx ↦ heq ▸ hBx⟩

/-- If $A \sqsubseteq B$ in $\mathcal{P}_{\mathcal{V}}(X)$ and there exists $x \in B$ with
$x \notin A$, then $A$ is strictly below $B$. -/
theorem Powerset.strictlyBelow_of_exists_mem_not_mem {X : Type u} {A B : Powerset.{v, u} X}
    (hAB : A ≤ B) (hx : ∃ x : X, (B x).Holds ∧ ¬ (A x).Holds) :
    StrictlyBelow Powerset.deltaComplete A B := by
  refine ⟨hAB, fun C hBC P heq ↦ ?_⟩
  obtain ⟨x, hBx, hnAx⟩ := hx
  have hCx : (C x).Holds := hBC x hBx
  have hSup : ((Powerset.deltaComplete.deltaSup (hAB.trans hBC) P.Carrier).1 x).Holds :=
    congrFun heq x ▸ hCx
  rcases (Powerset.holds_deltaSup_iff (hAB.trans hBC) P.Carrier x).mp hSup with hAx | ⟨_, hP⟩
  · exact False.elim (hnAx hAx)
  · exact (Omega.nonempty_carrier_iff P).mp hP

/-- For $X : \mathcal{V}$, if $A$ is strictly below $B$ in $\mathcal{P}_{\mathcal{V}}(X)$ and
membership in $A$ is decidable for every $y : X$, then there exists $x : X$ with $x \in B$ and
$x \notin A$. -/
theorem Powerset.exists_mem_not_mem_of_strictlyBelow_of_decidable {X : Type v}
    {A B : Powerset.{v, v} X} (hsb : StrictlyBelow Powerset.deltaComplete A B)
    (hdec : ∀ y : X, (A y).Holds ∨ ¬ (A y).Holds) :
    ∃ x : X, (B x).Holds ∧ ¬ (A x).Holds := by
  let P : Omega.{v} :=
    Omega.ofType (MereExists fun x : X ↦ (B x).Carrier × ((A x).Carrier → PEmpty.{v + 1}))
  have hP : P.Holds ↔ ∃ x : X, (B x).Holds ∧ ¬ (A x).Holds := by
    simp only [P, Omega.holds_ofType, MereExists.nonempty_iff]
    constructor
    · rintro ⟨x, ⟨⟨hb, hna⟩⟩⟩
      exact ⟨x, Omega.ofCarrier hb, fun ha ↦ PEmpty.elim (hna (Omega.toCarrier ha))⟩
    · rintro ⟨x, hb, hna⟩
      exact ⟨x, ⟨⟨Omega.toCarrier hb, fun ha ↦ False.elim (hna (Omega.ofCarrier ha))⟩⟩⟩
  refine hP.mp (hsb.2 B le_rfl P ?_)
  apply le_antisymm
  · intro x hBx
    rw [Powerset.holds_deltaSup_iff]
    cases hdec x with
    | inl hAx => exact Or.inl hAx
    | inr hnAx =>
      exact Or.inr ⟨hBx, (Omega.nonempty_carrier_iff P).mpr (hP.mpr ⟨x, hBx, hnAx⟩)⟩
  · exact deltaSup_le_right Powerset.deltaComplete (hsb.le.trans le_rfl) P.Carrier

/-- If $x \sqsubseteq y$ and $y$ is strictly below $z$, then $x$ is strictly below $z$. -/
theorem StrictlyBelow.of_le_of_strictlyBelow {X : Type u} [PartialOrder X]
    {dc : DeltaComplete.{v, u} X} {x y z : X}
    (hxy : x ≤ y) (hyz : StrictlyBelow dc y z) : StrictlyBelow dc x z := by
  refine ⟨hxy.trans hyz.le, fun w hzw P heq ↦ ?_⟩
  have hmono :
      (dc.deltaSup ((hxy.trans hyz.le).trans hzw) P.Carrier).1 ≤
        (dc.deltaSup (hyz.le.trans hzw) P.Carrier).1 :=
    deltaSup_mono_left dc hxy (hyz.le.trans hzw) P.Carrier
  have hle : w ≤ (dc.deltaSup (hyz.le.trans hzw) P.Carrier).1 := (le_of_eq heq).trans hmono
  have heq' : w = (dc.deltaSup (hyz.le.trans hzw) P.Carrier).1 :=
    le_antisymm hle (deltaSup_le_right dc (hyz.le.trans hzw) P.Carrier)
  exact hyz.2 w hzw P heq'

/-- If $x$ is strictly below $y$ and $y \sqsubseteq z$, then $x$ is strictly below $z$. -/
theorem StrictlyBelow.of_strictlyBelow_of_le {X : Type u} [PartialOrder X]
    {dc : DeltaComplete.{v, u} X} {x y z : X}
    (hxy : StrictlyBelow dc x y) (hyz : y ≤ z) : StrictlyBelow dc x z :=
  ⟨hxy.le.trans hyz, fun w hzw P heq ↦ hxy.2 w (hyz.trans hzw) P heq⟩

/-- An element $y$ of a $\delta_{\mathcal{V}}$-complete poset is *positive* if there exists some
$x : X$ strictly below $y$. -/
def IsPositiveElement {X : Type u} [PartialOrder X] (dc : DeltaComplete.{v, u} X) (y : X) :
    Prop :=
  ∃ x : X, StrictlyBelow dc x y

/-- Bridge between `IsPositiveElement` and the truncated existential `MereExists`. -/
theorem isPositiveElement_iff_nonempty_mereExists {X : Type u} [PartialOrder X]
    (dc : DeltaComplete.{v, u} X) (y : X) :
    IsPositiveElement dc y ↔
      Nonempty (MereExists fun x : X ↦ ULift.{u} (PLift (StrictlyBelow dc x y))) := by
  simp only [IsPositiveElement, MereExists.nonempty_iff]
  exact ⟨fun ⟨x, h⟩ ↦ ⟨x, ⟨⟨⟨h⟩⟩⟩⟩, fun ⟨x, ⟨⟨⟨h⟩⟩⟩⟩ ↦ ⟨x, h⟩⟩

/-- In a $\mathcal{V}$-sup-lattice, an element $y$ is positive if and only if $\bot$ is strictly
below $y$. -/
theorem SupLattice.bot_strictlyBelow_iff_isPositiveElement {X : Type u} [PartialOrder X]
    (sl : SupLattice.{v, u} X) (y : X) :
    StrictlyBelow sl.toDeltaComplete sl.bot y ↔ IsPositiveElement sl.toDeltaComplete y :=
  ⟨fun h ↦ ⟨sl.bot, h⟩, fun ⟨x, hxy⟩ ↦ hxy.of_le_of_strictlyBelow (sl.bot_le x)⟩

/-- In a $\mathcal{V}$-sup-lattice, $\bot$ is strictly below $y$ if and only if for every family
$\alpha : I \to X$ with $I : \mathcal{V}$, $y \sqsubseteq \bigvee \alpha$ implies that $I$ is
inhabited (Johnstone's positivity). -/
theorem SupLattice.bot_strictlyBelow_iff_forall_sup {X : Type u} [PartialOrder X]
    (sl : SupLattice.{v, u} X) (y : X) :
    StrictlyBelow sl.toDeltaComplete sl.bot y ↔
      ∀ (I : Type v) (α : I → X), y ≤ (sl.sup α).1 → Nonempty I := by
  constructor
  · intro hbot I α hy
    have hsup : StrictlyBelow sl.toDeltaComplete sl.bot (sl.sup α).1 :=
      hbot.of_strictlyBelow_of_le hy
    let P : Omega.{v} := Omega.ofType (Trunc I)
    have hEq :
        (sl.sup α).1 =
          (sl.toDeltaComplete.deltaSup ((sl.bot_le (sl.sup α).1).trans le_rfl) P.Carrier).1 := by
      apply le_antisymm
      · refine sl.sup_le fun i ↦ ?_
        have hp : P.Carrier := Omega.toCarrier ((Omega.holds_ofType (Trunc I)).mpr ⟨Trunc.mk i⟩)
        exact (sl.le_sup α i).trans (le_deltaSup_right sl.toDeltaComplete _ P.Carrier hp)
      · exact deltaSup_le_right sl.toDeltaComplete _ P.Carrier
    have hP : P.Holds := hsup.2 (sl.sup α).1 le_rfl P hEq
    exact nonempty_trunc_iff.mp ((Omega.holds_ofType (Trunc I)).mp hP)
  · intro hpos
    refine ⟨sl.bot_le y, fun z hyz P heq ↦ ?_⟩
    have hle :
        (sl.toDeltaComplete.deltaSup ((sl.bot_le y).trans hyz) P.Carrier).1 ≤
          (sl.sup fun _ : P.Carrier ↦ z).1 := by
      refine deltaSup_le sl.toDeltaComplete _ P.Carrier (sl.bot_le _) fun p ↦ ?_
      exact sl.le_sup (fun _ : P.Carrier ↦ z) p
    have hySup : y ≤ (sl.sup fun _ : P.Carrier ↦ z).1 := (hyz.trans (le_of_eq heq)).trans hle
    exact (Omega.nonempty_carrier_iff P).mp (hpos P.Carrier (fun _ ↦ z) hySup)

/-- In a $\mathcal{V}$-sup-lattice, $y$ is positive if and only if $y \sqsubseteq \bigvee \alpha$
implies $I$ is inhabited for all $\alpha : I \to X$ with $I : \mathcal{V}$. -/
theorem SupLattice.isPositiveElement_iff_forall_sup {X : Type u} [PartialOrder X]
    (sl : SupLattice.{v, u} X) (y : X) :
    IsPositiveElement sl.toDeltaComplete y ↔
      ∀ (I : Type v) (α : I → X), y ≤ (sl.sup α).1 → Nonempty I :=
  (sl.bot_strictlyBelow_iff_isPositiveElement y).symm.trans (sl.bot_strictlyBelow_iff_forall_sup y)

/-- A $\delta_{\mathcal{V}}$-complete poset $X$ is *positive* if it is equipped with designated
elements $x, y : X$ with $x$ strictly below $y$. -/
structure PositivePoset (X : Type u) [PartialOrder X] (dc : DeltaComplete.{v, u} X) : Type u where
  /-- The lower designated element $x$. -/
  lo : X
  /-- The upper designated element $y$. -/
  hi : X
  /-- Strictness witness $x \ll_{\delta} y$. -/
  strictlyBelow : StrictlyBelow dc lo hi

/-- Every positive poset is nontrivial. -/
def PositivePoset.toNontrivialPoset {X : Type u} [PartialOrder X] {dc : DeltaComplete.{v, u} X}
    (pp : PositivePoset X dc) : NontrivialPoset X where
  lo := pp.lo
  hi := pp.hi
  le := pp.strictlyBelow.le
  ne := pp.strictlyBelow.ne

/-- $\Omega_{\mathcal{V}}$ is a positive poset, witnessed by
$\mathsf{0}_{\mathcal{V}} \ll_{\delta} \mathsf{1}_{\mathcal{V}}$. -/
def Omega.positivePoset : PositivePoset Omega.{v} Omega.deltaComplete where
  lo := Omega.false
  hi := Omega.true
  strictlyBelow := (Omega.false_strictlyBelow_iff Omega.true).mpr (Omega.holds_true.mpr trivial)

/-- $\Omega_{\lnot\lnot,\mathcal{V}}$ is a nontrivial poset, witnessed by
$\mathsf{0}_{\mathcal{V}} \sqsubseteq \mathsf{1}_{\mathcal{V}}$ and
$\mathsf{0}_{\mathcal{V}} \neq \mathsf{1}_{\mathcal{V}}$. -/
def OmegaNotNot.nontrivialPoset : NontrivialPoset OmegaNotNot.{v} where
  lo := OmegaNotNot.false
  hi := OmegaNotNot.true
  le := bot_le
  ne := OmegaNotNot.false_ne_true

/-- The pair $(\mathsf{0}_{\mathcal{V}}, P)$ witnesses nontriviality of $\Omega_{\mathcal{V}}$
if and only if $\lnot\lnot P$ holds. -/
theorem Omega.nontrivial_iff (P : Omega.{v}) :
    (Omega.false ≤ P ∧ Omega.false ≠ P) ↔ ¬¬ P.Holds :=
  ⟨fun h ↦ (Omega.false_ne_iff P).mp h.2, fun h ↦ ⟨bot_le, (Omega.false_ne_iff P).mpr h⟩⟩

/-- The pair $(\mathsf{0}_{\mathcal{V}}, P)$ witnesses positivity of $\Omega_{\mathcal{V}}$ if
and only if $P$ holds. -/
theorem Omega.positive_iff (P : Omega.{v}) :
    StrictlyBelow Omega.deltaComplete Omega.false P ↔ P.Holds :=
  Omega.false_strictlyBelow_iff P

/-- A subset $A : \mathcal{P}_{\mathcal{V}}(X)$ is *nonempty* if $A \neq \emptyset$. -/
def Powerset.IsNonempty {X : Type u} (A : Powerset.{v, u} X) : Prop :=
  A ≠ Powerset.empty

/-- A subset $A : \mathcal{P}_{\mathcal{V}}(X)$ is *inhabited* if there exists $x : X$ such that
$A(x)$ holds. -/
def Powerset.IsInhabited {X : Type u} (A : Powerset.{v, u} X) : Prop :=
  ∃ x : X, (A x).Holds

/-- The pair $(\emptyset, A)$ witnesses nontriviality of $\mathcal{P}_{\mathcal{V}}(X)$ if and
only if $A$ is nonempty ($A \neq \emptyset$). -/
theorem Powerset.nontrivial_iff {X : Type u} (A : Powerset.{v, u} X) :
    (Powerset.empty ≤ A ∧ Powerset.empty ≠ A) ↔ Powerset.IsNonempty A := by
  simp only [Powerset.IsNonempty, ← Powerset.bot_eq_empty, bot_le, true_and, ne_comm]

/-- For $X : \mathcal{V}$, the pair $(\emptyset, A)$ witnesses positivity of
$\mathcal{P}_{\mathcal{V}}(X)$ if and only if $A$ is inhabited. -/
theorem Powerset.positive_iff {X : Type v} (A : Powerset.{v, v} X) :
    StrictlyBelow Powerset.deltaComplete Powerset.empty A ↔ Powerset.IsInhabited A := by
  constructor
  · intro hsb
    obtain ⟨x, hAx, _⟩ :=
      Powerset.exists_mem_not_mem_of_strictlyBelow_of_decidable hsb
        (fun _ ↦ Or.inr Omega.holds_false.mp)
    exact ⟨x, hAx⟩
  · rintro ⟨x, hAx⟩
    exact Powerset.strictlyBelow_of_exists_mem_not_mem bot_le
      ⟨x, hAx, Omega.holds_false.mp⟩

/-- In a $\mathcal{V}$-dcpo $D$, $x$ is *way below* $y$ ($x \ll y$) if for every directed family
$\alpha : I \to D$ with $I : \mathcal{V}$ and $y \sqsubseteq \bigvee \alpha$, there exists
$i : I$ with $x \sqsubseteq \alpha(i)$. -/
def WayBelow {X : Type u} [PartialOrder X] (D : DCPO.{v, u} X) (x y : X) : Prop :=
  ∀ {I : Type v} (α : I → X) (hdir : IsDirectedFamily α),
    y ≤ (D.dirSup α hdir).1 → ∃ i : I, x ≤ α i

/-- An element $x$ of a $\mathcal{V}$-dcpo $D$ is *compact* if $x \ll x$. -/
def IsCompact {X : Type u} [PartialOrder X] (D : DCPO.{v, u} X) (x : X) : Prop :=
  WayBelow D x x

/-- If $x \sqsubseteq y$ are unequal elements of a $\mathcal{V}$-dcpo $D$ and $y$ is compact,
then $x$ is strictly below $y$ constructively. -/
theorem strictlyBelow_of_le_ne_of_isCompact {X : Type u} [PartialOrder X]
    (D : DCPO.{v, u} X) {x y : X} (hxy : x ≤ y) (hne : x ≠ y) (hy : IsCompact D y) :
    StrictlyBelow D.toDeltaComplete x y := by
  refine ⟨hxy, fun z hyz P heq ↦ ?_⟩
  have hle :
      y ≤ (D.dirSup (deltaFamily x z P.Carrier)
        (isDirectedFamily_deltaFamily (hxy.trans hyz) P.Carrier)).1 :=
    hyz.trans (le_of_eq heq)
  obtain ⟨i, hi⟩ := hy (deltaFamily x z P.Carrier)
    (isDirectedFamily_deltaFamily (hxy.trans hyz) P.Carrier) hle
  cases i with
  | inl _ => exact False.elim (hne (le_antisymm hxy hi))
  | inr p => exact Omega.ofCarrier p

/-- A compact element $x$ of a $\mathcal{V}$-dcpo with a least element $\bot$ is positive if and
only if $x \neq \bot$. -/
theorem isPositiveElement_iff_ne_bot_of_isCompact {X : Type u} [PartialOrder X] [OrderBot X]
    (D : DCPO.{v, u} X) {x : X} (hx : IsCompact D x) :
    IsPositiveElement D.toDeltaComplete x ↔ x ≠ ⊥ := by
  constructor
  · rintro ⟨y, hyx⟩ hbot
    exact hyx.ne (le_antisymm hyx.le (hbot ▸ bot_le))
  · intro hne
    exact ⟨⊥, strictlyBelow_of_le_ne_of_isCompact D bot_le hne.symm hx⟩

/-- `Omega.true` is constructively compact in `Omega.supLattice.toDCPO`. -/
theorem Omega.true_isCompact : IsCompact Omega.supLattice.{v}.toDCPO Omega.true := by
  intro I α _ hle
  obtain ⟨i, hi⟩ := (Omega.holds_iSup α).mp (hle (Omega.holds_true.mpr trivial))
  exact ⟨i, fun _ ↦ hi⟩

/-- `Omega.true` is constructively positive in `Omega.supLattice.toDCPO.toDeltaComplete` via
compactness (`Omega.true_isCompact`). -/
theorem Omega.isPositiveElement_true_via_isCompact :
    IsPositiveElement Omega.supLattice.{v}.toDCPO.toDeltaComplete Omega.true := by
  rw [isPositiveElement_iff_ne_bot_of_isCompact Omega.supLattice.{v}.toDCPO
    Omega.true_isCompact, Omega.bot_eq_false]
  exact Omega.false_ne_true.symm

end Papers.arxiv_2111_00482

end

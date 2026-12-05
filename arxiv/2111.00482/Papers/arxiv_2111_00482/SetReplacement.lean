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

public import Papers.arxiv_2111_00482.TruncationsAndQuotients

/-!
# Propositional Truncations from Set Quotients and Set Replacement (`arXiv:2111.00482v5`, §§3.3–3.4)

This module formalizes Section 3.3 ("Propositional Truncations from Set Quotients") and
Section 3.4 ("Set Replacement") of Tom de Jong and Martín Hötzel Escardó, *On Small Types in
Univalent Foundations* (`arXiv:2111.00482v5`):

- Axiomatic set quotients `AbstractSetQuotient` characterized purely by their universal property
  (`desc`, `desc_eta`, `desc_unique`), existence of set quotients `HasSetQuotients`, constructive
  derivation of dependent subsingleton induction `AbstractSetQuotient.ind` and `indProp` from the
  universal property, `desc'`/`desc'_eta`/`desc'_unique`/`desc_unique_contractible` for arbitrary
  target universe $\mathcal{T}$, uniqueness up to unique equivalence, transport along equivalences
  `AbstractSetQuotient.ofEquiv`, and instantiations `setQuotientToAbstract` (on `SetQuotient`)
  and `setQuotientFToAbstract` (on `SetQuotientF`).
- Construction of propositional truncations from set quotients via the indiscrete equivalence
  relation $x \approx_{\mathsf{1}} y :\equiv \mathsf{1}$, universe comparison for
  $\mathcal{U} \ge \mathcal{U}_1$ and $F(\mathcal{U}) = \mathcal{U}_1 \sqcup \mathcal{U}$ (both
  for `SetQuotient` and `SetQuotientF`), and automatic effectiveness of arbitrary axiomatic set
  quotients proved both directly via `SetQuotient` and constructively from
  `AbstractSetQuotient (indiscreteEquivRel ...)` via `propTrunc_of_abstractSetQuotient` and
  `SetQuotientF` (`abstractSetQuotient_effective_from_propTrunc`, without Lean's `Trunc` or
  `Classical.choice`).
- The set replacement principle `SetReplacement`, existence of small set quotients
  `HasSmallSetQuotients`, derivation of small set quotients from
  $\Omega\text{-}\mathrm{Resizing}_{\mathcal{V}}$, and the constructive and propositional
  equivalence between set replacement and small set quotients.

## Main declarations

- `Papers.arxiv_2111_00482.AbstractSetQuotient`
- `Papers.arxiv_2111_00482.HasSetQuotients`
- `Papers.arxiv_2111_00482.AbstractSetQuotient.desc'`
- `Papers.arxiv_2111_00482.AbstractSetQuotient.desc'_eta`
- `Papers.arxiv_2111_00482.AbstractSetQuotient.desc'_unique`
- `Papers.arxiv_2111_00482.AbstractSetQuotient.ind`
- `Papers.arxiv_2111_00482.AbstractSetQuotient.indProp`
- `Papers.arxiv_2111_00482.AbstractSetQuotient.desc_unique_contractible`
- `Papers.arxiv_2111_00482.AbstractSetQuotient.equiv`
- `Papers.arxiv_2111_00482.AbstractSetQuotient.uniqueEquiv`
- `Papers.arxiv_2111_00482.AbstractSetQuotient.ofEquiv`
- `Papers.arxiv_2111_00482.setQuotientToAbstract`
- `Papers.arxiv_2111_00482.hasSetQuotients_of_setQuotient`
- `Papers.arxiv_2111_00482.setQuotientFToAbstract`
- `Papers.arxiv_2111_00482.setQuotientFToAbstract_of_propTrunc`
- `Papers.arxiv_2111_00482.indiscreteEquivRel`
- `Papers.arxiv_2111_00482.propTrunc_of_abstractSetQuotient`
- `Papers.arxiv_2111_00482.nonempty_propTrunc_of_hasSetQuotients`
- `Papers.arxiv_2111_00482.indiscreteSetQuotient_universe_equiv`
- `Papers.arxiv_2111_00482.indiscreteSetQuotientF_equiv_shiftedTrunc`
- `Papers.arxiv_2111_00482.abstractSetQuotientEquivSetQuotient`
- `Papers.arxiv_2111_00482.abstractSetQuotient_effective`
- `Papers.arxiv_2111_00482.abstractSetQuotient_effective_from_propTrunc`
- `Papers.arxiv_2111_00482.abstractSetQuotient_effective_of_hasSetQuotients`
- `Papers.arxiv_2111_00482.SetReplacement`
- `Papers.arxiv_2111_00482.HasSmallSetQuotients`
- `Papers.arxiv_2111_00482.smallSetQuotient_of_setReplacement`
- `Papers.arxiv_2111_00482.kernelEquivRelOfLocallySmall`
- `Papers.arxiv_2111_00482.setReplacement_of_smallSetQuotient`
- `Papers.arxiv_2111_00482.hasSmallSetQuotients_of_setReplacement`
- `Papers.arxiv_2111_00482.setReplacement_of_hasSmallSetQuotients`
- `Papers.arxiv_2111_00482.setReplacement_iff_hasSmallSetQuotients`

## Source correspondence

- Section 3.3 (Def 3.22, Thm 3.23, Thm 3.24, Rem 3.25, Thm 3.26):
  `AbstractSetQuotient`, `HasSetQuotients`, `AbstractSetQuotient.desc'`,
  `AbstractSetQuotient.desc'_eta`, `AbstractSetQuotient.desc'_unique`, `AbstractSetQuotient.ind`,
  `AbstractSetQuotient.indProp`, `AbstractSetQuotient.desc_unique_contractible`,
  `AbstractSetQuotient.equiv`, `AbstractSetQuotient.uniqueEquiv`, `AbstractSetQuotient.ofEquiv`,
  `setQuotientToAbstract`, `hasSetQuotients_of_setQuotient`, `setQuotientFToAbstract`,
  `setQuotientFToAbstract_of_propTrunc`, `indiscreteEquivRel`, `propTrunc_of_abstractSetQuotient`,
  `nonempty_propTrunc_of_hasSetQuotients`, `indiscreteSetQuotient_equiv_trunc`,
  `indiscreteSetQuotient_universe_equiv`, `indiscreteSetQuotient_equiv_shiftedTrunc`,
  `indiscreteSetQuotientFToAbstract`, `indiscreteSetQuotientF_equiv_shiftedTrunc`,
  `abstractSetQuotientEquivSetQuotient`, `abstractSetQuotient_effective`,
  `abstractSetQuotient_effective_from_propTrunc`,
  `abstractSetQuotient_effective_of_hasSetQuotients`.
- Section 3.4 (Def 3.27, Def 3.28, Thm 3.29):
  `SetReplacement`, `HasSmallSetQuotients`, `hasSmallSetQuotients_iff_hasSetQuotients`,
  `smallSetQuotient_of_omegaSmallSingle`, `hasSmallSetQuotients_of_omegaResizingSingle`,
  `smallSetQuotient_of_setReplacement`, `hasSmallSetQuotients_of_setReplacement`,
  `kernelEquivRelOfLocallySmall`, `abstractSetQuotientKernelEquivMapImage`,
  `setReplacement_of_smallSetQuotient`, `setReplacement_of_hasSmallSetQuotients`,
  `setReplacement_iff_hasSmallSetQuotients`, `setReplacement_single_iff_hasSmallSetQuotients`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_00482

/-! ### Section 3.3: Propositional Truncations from Set Quotients -/

section AbstractQuotients

universe v u w t s w' t' w_aux t_aux

/-- Universal-property data for an axiomatic set quotient of $X : \mathcal{U}$ by $R$ on a given
carrier `Carrier : Type w` into target types in $\mathcal{W} \sqcup \mathcal{T}$. -/
structure AbstractSetQuotientData {X : Type u} (R : TypeEquivRel.{v, u} X)
    (Carrier : Type w) : Type (max (w + 1) u (t + 1)) where
  /-- The canonical quotient projection $\eta : X \to X / {\approx}$. -/
  eta : X → Carrier
  /-- The projection $\eta$ respects the equivalence relation $R$. -/
  eta_respects : RespectsEquivRel R eta
  /-- Universal descent map $\bar{f} : X / {\approx} \to A$ for any set
  $A : \mathcal{W} \sqcup \mathcal{T}$ and function $f : X \to A$ respecting $R$. -/
  desc : ∀ {A : Type (max w t)} (f : X → A), RespectsEquivRel R f → (Carrier → A)
  /-- Computation identity $\bar{f}(\eta(x)) = f(x)$. -/
  desc_eta : ∀ {A : Type (max w t)} (f : X → A) (hf : RespectsEquivRel R f) (x : X),
    desc f hf (eta x) = f x
  /-- Uniqueness of the universal factorization: any $g : X / {\approx} \to A$ agreeing with
  $f$ on $\eta$ equals $\bar{f}$. -/
  desc_unique : ∀ {A : Type (max w t)} (f : X → A) (hf : RespectsEquivRel R f)
    (g : Carrier → A), (∀ x : X, g (eta x) = f x) → g = desc f hf

/-- An axiomatic set quotient of a type $X : \mathcal{U}$ by a $\mathcal{V}$-valued equivalence
relation $R$ with carrier in $\mathcal{W}$, characterized solely by its universal property into
$\mathcal{W} \sqcup \mathcal{T}$ (`AbstractSetQuotientData`). -/
structure AbstractSetQuotient {X : Type u} (R : TypeEquivRel.{v, u} X) :
    Type (max (w + 1) u (t + 1)) where
  /-- The quotient carrier type $X / {\approx} : \mathcal{W}$. -/
  Carrier : Type w
  /-- The canonical projection and universal-property factorization data on `Carrier`. -/
  toData : AbstractSetQuotientData.{v, u, w, t} R Carrier

/-- Existence of set quotients: every type $X : \mathcal{U}$ and $\mathcal{V}$-valued equivalence
relation $R$ on $X$ admit an axiomatic set quotient with carrier in $\mathcal{W}$ and universal
elimination into $\mathcal{W} \sqcup \mathcal{T}$. -/
def HasSetQuotients.{u₁, v₁, w₁, t₁} : Prop :=
  ∀ (X : Type u₁) (R : TypeEquivRel.{v₁, u₁} X),
    Nonempty (AbstractSetQuotient.{v₁, u₁, w₁, t₁} R)

namespace AbstractSetQuotient

/-- Construct an `AbstractSetQuotient` directly from its carrier, projection, and universal
property components. -/
def mkOfUP {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Carrier : Type w) (eta : X → Carrier) (eta_respects : RespectsEquivRel R eta)
    (desc : ∀ {A : Type (max w t)} (f : X → A), RespectsEquivRel R f → (Carrier → A))
    (desc_eta : ∀ {A : Type (max w t)} (f : X → A) (hf : RespectsEquivRel R f) (x : X),
      desc f hf (eta x) = f x)
    (desc_unique : ∀ {A : Type (max w t)} (f : X → A) (hf : RespectsEquivRel R f)
      (g : Carrier → A), (∀ x : X, g (eta x) = f x) → g = desc f hf) :
    AbstractSetQuotient.{v, u, w, t} R :=
  ⟨Carrier, ⟨eta, eta_respects, desc, desc_eta, desc_unique⟩⟩

/-- The canonical quotient projection $\eta : X \to X / {\approx}$. -/
def eta {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, t} R) : X → Q.Carrier :=
  Q.toData.eta

/-- The projection $\eta$ respects the equivalence relation $R$. -/
lemma eta_respects {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, t} R) : RespectsEquivRel R Q.eta :=
  Q.toData.eta_respects

/-- Universal descent map $\bar{f} : X / {\approx} \to A$ into any target type
$A : \mathcal{T}$, obtained by lifting $A$ to $\mathcal{W} \sqcup \mathcal{T}$ via `ULift`. -/
def desc' {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, t} R) {A : Type t}
    (f : X → A) (hf : RespectsEquivRel R f) (q : Q.Carrier) : A :=
  (Q.toData.desc (fun x ↦ ULift.up.{w, t} (f x))
    (fun x y hxy ↦ congrArg ULift.up (hf x y hxy)) q).down

/-- Computation identity $\bar{f}(\eta(x)) = f(x)$ for `desc'`. -/
@[simp]
lemma desc'_eta {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, t} R) {A : Type t}
    (f : X → A) (hf : RespectsEquivRel R f) (x : X) :
    Q.desc' f hf (Q.eta x) = f x :=
  congrArg ULift.down
    (Q.toData.desc_eta (fun y ↦ ULift.up.{w, t} (f y))
      (fun x₁ x₂ hxy ↦ congrArg ULift.up (hf x₁ x₂ hxy)) x)

/-- Uniqueness of the universal descent map `Q.desc' f hf` for any target type
$A : \mathcal{T}$. -/
lemma desc'_unique {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, t} R) {A : Type t}
    (f : X → A) (hf : RespectsEquivRel R f) (g : Q.Carrier → A)
    (hg : ∀ x : X, g (Q.eta x) = f x) : g = Q.desc' f hf := by
  have hLift : (fun q ↦ ULift.up.{w, t} (g q)) =
      Q.toData.desc (fun x ↦ ULift.up.{w, t} (f x))
        (fun x y hxy ↦ congrArg ULift.up (hf x y hxy)) :=
    Q.toData.desc_unique (fun x ↦ ULift.up.{w, t} (f x))
      (fun x y hxy ↦ congrArg ULift.up (hf x y hxy))
      (fun q ↦ ULift.up.{w, t} (g q))
      (fun x ↦ congrArg ULift.up (hg x))
  funext q
  exact congrArg ULift.down (congrFun hLift q)

/-- Universal descent map into target types $A : \mathcal{T}$ (alias for `desc'`; use
`Q.toData.desc` for targets in $\mathcal{W} \sqcup \mathcal{T}$). -/
abbrev desc {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, t} R) {A : Type t}
    (f : X → A) (hf : RespectsEquivRel R f) : Q.Carrier → A :=
  Q.desc' f hf

/-- Computation identity $\bar{f}(\eta(x)) = f(x)$ for `desc`. -/
lemma desc_eta {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, t} R) {A : Type t}
    (f : X → A) (hf : RespectsEquivRel R f) (x : X) :
    Q.desc f hf (Q.eta x) = f x :=
  Q.desc'_eta f hf x

/-- Uniqueness of `Q.desc f hf` for target types $A : \mathcal{T}$. -/
lemma desc_unique {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, t} R) {A : Type t}
    (f : X → A) (hf : RespectsEquivRel R f) (g : Q.Carrier → A)
    (hg : ∀ x : X, g (Q.eta x) = f x) : g = Q.desc f hf :=
  Q.desc'_unique f hf g hg

/-- Set quotient induction into any subsingleton-valued family $P : X / {\approx} \to
\mathcal{T}$, derived constructively from the universal property (`toData.desc`, `toData.desc_eta`,
`toData.desc_unique`) via $S :\equiv \Sigma_{q : X / {\approx}} P(q)$. -/
def ind {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, t} R)
    (P : Q.Carrier → Type t) [∀ q, Subsingleton (P q)]
    (h : ∀ x : X, P (Q.eta x)) (q : Q.Carrier) : P q :=
  let f : X → Σ q' : Q.Carrier, P q' := fun x ↦ ⟨Q.eta x, h x⟩
  have hf : RespectsEquivRel R f := fun x y hxy ↦ by
    have hEta : Q.eta x = Q.eta y := Q.eta_respects x y hxy
    have hHEq : ∀ {a b : Q.Carrier} (hab : a = b) (pa : P a) (pb : P b), HEq pa pb := by
      rintro a _ rfl pa pb
      exact heq_of_eq (Subsingleton.elim pa pb)
    exact Sigma.ext hEta (hHEq hEta (h x) (h y))
  let fbar : Q.Carrier → Σ q' : Q.Carrier, P q' := Q.toData.desc f hf
  let etaLift : X → ULift.{t, w} Q.Carrier := fun x ↦ ULift.up.{t, w} (Q.eta x)
  have hEtaLift : RespectsEquivRel R etaLift :=
    fun x y hxy ↦ congrArg ULift.up (Q.eta_respects x y hxy)
  have hComp : (fun q' ↦ ULift.up.{t, w} (fbar q').1) = Q.toData.desc etaLift hEtaLift :=
    Q.toData.desc_unique etaLift hEtaLift (fun q' ↦ ULift.up.{t, w} (fbar q').1) fun x ↦
      congrArg (fun s ↦ ULift.up.{t, w} s.1) (Q.toData.desc_eta f hf x)
  have hId : (fun q' ↦ ULift.up.{t, w} q') = Q.toData.desc etaLift hEtaLift :=
    Q.toData.desc_unique etaLift hEtaLift (fun q' ↦ ULift.up.{t, w} q') fun _ ↦ rfl
  have hSec : (fbar q).1 = q :=
    congrArg ULift.down (congrFun (hComp.trans hId.symm) q)
  hSec ▸ (fbar q).2

/-- `Prop`-valued set quotient induction, derived constructively from `ind` via
`ULift.{t} (PLift (P q))`. -/
theorem indProp {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, t} R) (P : Q.Carrier → Prop)
    (h : ∀ x : X, P (Q.eta x)) (q : Q.Carrier) : P q :=
  (Q.ind (fun q' ↦ ULift.{t} (PLift (P q'))) (fun x ↦ ⟨⟨h x⟩⟩) q).down.down

/-- Contractibility (unique existence) of the universal factorization `Q.desc' f hf` into any
set $A : \mathcal{T}$. -/
@[instance_reducible]
def desc_unique_contractible {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, t} R) {A : Type t}
    (f : X → A) (hf : RespectsEquivRel R f) :
    Unique { g : Q.Carrier → A // ∀ x : X, g (Q.eta x) = f x } where
  default := ⟨Q.desc' f hf, Q.desc'_eta f hf⟩
  uniq g := Subtype.ext (Q.desc'_unique f hf g.1 g.2)

/-- Constructive equivalence between any two axiomatic set quotients of $(X, R)$ whose
elimination universes cover each other's carriers. -/
def equiv {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q₁ : AbstractSetQuotient.{v, u, w, t} R) (Q₂ : AbstractSetQuotient.{v, u, t, w} R) :
    Q₁.Carrier ≃ Q₂.Carrier where
  toFun := Q₁.desc' Q₂.eta Q₂.eta_respects
  invFun := Q₂.desc' Q₁.eta Q₁.eta_respects
  left_inv q :=
    Q₁.indProp
      (fun q' ↦ Q₂.desc' Q₁.eta Q₁.eta_respects (Q₁.desc' Q₂.eta Q₂.eta_respects q') = q')
      (fun x ↦ by rw [Q₁.desc'_eta, Q₂.desc'_eta]) q
  right_inv q :=
    Q₂.indProp
      (fun q' ↦ Q₁.desc' Q₂.eta Q₂.eta_respects (Q₂.desc' Q₁.eta Q₁.eta_respects q') = q')
      (fun x ↦ by rw [Q₂.desc'_eta, Q₁.desc'_eta]) q

@[simp]
lemma equiv_eta {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q₁ : AbstractSetQuotient.{v, u, w, t} R) (Q₂ : AbstractSetQuotient.{v, u, t, w} R)
    (x : X) : Q₁.equiv Q₂ (Q₁.eta x) = Q₂.eta x :=
  Q₁.desc'_eta Q₂.eta Q₂.eta_respects x

/-- Any two axiomatic set quotients of $(X, R)$ are equivalent by a unique equivalence commuting
with `eta`. -/
@[instance_reducible]
def uniqueEquiv {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q₁ : AbstractSetQuotient.{v, u, w, t} R) (Q₂ : AbstractSetQuotient.{v, u, t, w} R) :
    Unique { e : Q₁.Carrier ≃ Q₂.Carrier // ∀ x : X, e (Q₁.eta x) = Q₂.eta x } where
  default := ⟨Q₁.equiv Q₂, Q₁.equiv_eta Q₂⟩
  uniq e := by
    apply Subtype.ext
    apply Equiv.ext
    intro q
    refine Q₁.indProp (fun q' ↦ e.1 q' = Q₁.equiv Q₂ q') ?_ q
    intro x
    rw [e.2 x, Q₁.equiv_eta]

/-- Transport an axiomatic set quotient `Q` along an equivalence $e : Y \simeq Q.\mathrm{Carrier}$,
producing a new axiomatic set quotient with carrier $Y : \mathcal{S}$ and elimination universe
$\mathcal{T}$ (lifting targets in $\mathcal{S} \sqcup \mathcal{T}$ via `ULift`). -/
def ofEquiv {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, max s t} R) {Y : Type s} (e : Y ≃ Q.Carrier) :
    AbstractSetQuotient.{v, u, s, t} R :=
  mkOfUP Y (fun x ↦ e.symm (Q.eta x))
    (fun x y hxy ↦ congrArg e.symm (Q.eta_respects x y hxy))
    (fun f hf y ↦
      (Q.toData.desc (fun x ↦ ULift.up.{w, max s t} (f x))
        (fun x y hxy ↦ congrArg ULift.up (hf x y hxy)) (e y)).down)
    (fun f hf x ↦ by
      change (Q.toData.desc (fun y ↦ ULift.up.{w, max s t} (f y))
        (fun x₁ x₂ hxy ↦ congrArg ULift.up (hf x₁ x₂ hxy)) (e (e.symm (Q.eta x)))).down = f x
      rw [Equiv.apply_symm_apply]
      exact congrArg ULift.down
        (Q.toData.desc_eta (fun y ↦ ULift.up.{w, max s t} (f y))
          (fun x₁ x₂ hxy ↦ congrArg ULift.up (hf x₁ x₂ hxy)) x))
    (fun f hf g hg ↦ by
      have hLift : (fun q ↦ ULift.up.{w, max s t} (g (e.symm q))) =
          Q.toData.desc (fun x ↦ ULift.up.{w, max s t} (f x))
            (fun x y hxy ↦ congrArg ULift.up (hf x y hxy)) :=
        Q.toData.desc_unique (fun x ↦ ULift.up.{w, max s t} (f x))
          (fun x y hxy ↦ congrArg ULift.up (hf x y hxy))
          (fun q ↦ ULift.up.{w, max s t} (g (e.symm q)))
          (fun x ↦ congrArg ULift.up (hg x))
      funext y
      have hEq := congrArg ULift.down (congrFun hLift (e y))
      simpa [Equiv.symm_apply_apply] using hEq)

lemma ofEquiv_eta {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, max s t} R) {Y : Type s} (e : Y ≃ Q.Carrier) (x : X) :
    (Q.ofEquiv e).eta x = e.symm (Q.eta x) :=
  rfl

end AbstractSetQuotient

/-- Restrict the elimination universe of a propositional truncation from
$\mathcal{W} \sqcup \mathcal{S}$ to $\mathcal{W}$ via `ULift`. -/
def PropTrunc.restrictElim {X : Type u} (T : PropTrunc.{v, u, max w s} X) :
    PropTrunc.{v, u, w} X where
  Carrier := T.Carrier
  isSubsingleton := T.isSubsingleton
  toTrunc := T.toTrunc
  lift := @fun P _ f z ↦
    have : Subsingleton (ULift.{s, w} P) := Equiv.ulift.subsingleton
    (T.lift (fun x ↦ ULift.up.{s, w} (f x)) z).down

/-- The resizing-free set quotient `SetQuotient R` constructively satisfies the axiomatic
set-quotient specification for every elimination universe $\mathcal{T}$. -/
def setQuotientToAbstract {X : Type u} (R : TypeEquivRel.{v, u} X) :
    AbstractSetQuotient.{v, u, max u (v + 1), t} R :=
  AbstractSetQuotient.mkOfUP (SetQuotient R) (quotEta R) (quotEta_respects R)
    (fun f hf ↦ setQuotientDesc R f hf)
    (fun f hf x ↦ setQuotientDesc_quotEta R f hf x)
    (fun f hf g hg ↦ congrArg Subtype.val ((setQuotient_universal_property R f hf).uniq ⟨g, hg⟩))

/-- The resizing-free quotient construction `SetQuotient` constructively yields
`HasSetQuotients` at carrier universe $\mathcal{U} \sqcup \mathcal{V}^+$ for every
elimination universe $\mathcal{T}$. -/
theorem hasSetQuotients_of_setQuotient :
    HasSetQuotients.{u, v, max u (v + 1), t} :=
  fun _ R ↦ ⟨setQuotientToAbstract R⟩

/-- Any truncation-parameterized set quotient `SetQuotientF R T` constructively satisfies the
axiomatic set-quotient specification `AbstractSetQuotient` for elimination universe $\mathcal{T}$
when equipped with truncation families `T'` and `T_aux` covering
$\mathcal{U} \sqcup \mathcal{V}^+ \sqcup \mathcal{W} \sqcup \mathcal{T}$. -/
def setQuotientFToAbstract {X : Type u} (R : TypeEquivRel.{v, u} X)
    (T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, w'} (HoTTFiber (relClassMap R) c))
    (T' : ∀ q : SetQuotientF R T,
      PropTrunc.{w', u, max (max u (v + 1) w) t w_aux} (HoTTFiber (quotEtaF R T) q))
    (T_aux : ∀ (P : X → Prop),
      PropTrunc.{w_aux, u, t_aux} (Σ x : X, PLift (P x))) :
    AbstractSetQuotient.{v, u, max u (v + 1) w, t} R :=
  AbstractSetQuotient.mkOfUP (SetQuotientF R T) (quotEtaF R T) (quotEtaF_respects R T)
    (fun f hf ↦
      setQuotientFDesc R T T' f hf (fun q a ↦ T_aux fun x ↦ quotEtaF R T x = q ∧ f x = a))
    (fun f hf x ↦
      setQuotientFDesc_quotEtaF R T T' f hf
        (fun q a ↦ T_aux fun x ↦ quotEtaF R T x = q ∧ f x = a) x)
    (fun f hf g hg ↦
      congrArg Subtype.val
        ((setQuotientF_universal_property R T T' f hf
          (fun q a ↦ T_aux fun x ↦ quotEtaF R T x = q ∧ f x = a)).uniq ⟨g, hg⟩))

/-- Construct an `AbstractSetQuotient` backed by `SetQuotientF` from any universe-$\mathcal{W}$
propositional truncation operator on `Type u` eliminating into
$\mathcal{U} \sqcup \mathcal{V}^+ \sqcup \mathcal{W} \sqcup \mathcal{T}$. -/
def setQuotientFToAbstract_of_propTrunc {X : Type u} (R : TypeEquivRel.{v, u} X)
    (trunc : ∀ Z : Type u, PropTrunc.{w, u, max (max u (v + 1) w) t} Z) :
    AbstractSetQuotient.{v, u, max u (v + 1) w, t} R :=
  let T : ∀ c : X → Omega.{v}, PropTrunc.{w, u, w} (HoTTFiber (relClassMap R) c) :=
    fun c ↦ PropTrunc.restrictElim.{w, u, w, max (max u (v + 1)) t}
      (trunc (HoTTFiber (relClassMap R) c))
  setQuotientFToAbstract R T
    (fun q ↦ trunc (HoTTFiber (quotEtaF R T) q))
    (fun P ↦ trunc (Σ x : X, PLift (P x)))

/-- The indiscrete $\mathcal{U}_0$-valued equivalence relation $x \approx_{\mathsf{1}} y :\equiv
\mathsf{1}$ on a type $X : \mathcal{U}$. -/
def indiscreteEquivRel (X : Type u) : TypeEquivRel.{0, u} X where
  rel _ _ := PUnit.{1}
  subsingleton _ _ := inferInstance
  refl _ := PUnit.unit
  symm _ := PUnit.unit
  trans _ _ := PUnit.unit

/-- Any axiomatic set quotient of $X$ by the indiscrete equivalence relation
$\approx_{\mathsf{1}}$ is constructively a propositional truncation of $X$. -/
def propTrunc_of_abstractSetQuotient {X : Type u}
    (Q : AbstractSetQuotient.{0, u, w, t} (indiscreteEquivRel X)) :
    PropTrunc.{w, u, t} X where
  Carrier := Q.Carrier
  isSubsingleton :=
    ⟨fun q₁ q₂ ↦
      Q.indProp (fun q ↦ q = q₂)
        (fun x ↦ Q.indProp (fun q' ↦ Q.eta x = q')
          (fun y ↦ Q.eta_respects x y PUnit.unit) q₂)
        q₁⟩
  toTrunc := Q.eta
  lift := @fun _ _ f ↦ Q.desc' f (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- If axiomatic set quotients exist for the indiscrete relation, then every type admits a
propositional truncation. -/
theorem nonempty_propTrunc_of_hasSetQuotients
    (hQ : HasSetQuotients.{u, 0, w, t}) (X : Type u) :
    Nonempty (PropTrunc.{w, u, t} X) :=
  let ⟨Q⟩ := hQ X (indiscreteEquivRel X)
  ⟨propTrunc_of_abstractSetQuotient Q⟩

/-- Propositional truncation of $X : \mathcal{U}$ realized in $\mathcal{U} \sqcup \mathcal{U}_1$
as `SetQuotient (indiscreteEquivRel X)`. -/
def indiscreteSetQuotientPropTrunc (X : Type u) : PropTrunc.{max u 1, u, t} X :=
  propTrunc_of_abstractSetQuotient (setQuotientToAbstract.{0, u, t} (indiscreteEquivRel X))

/-- Constructive equivalence between `SetQuotient (indiscreteEquivRel X)` and `Trunc X` for any
type $X : \mathcal{U}$. -/
def indiscreteSetQuotient_equiv_trunc (X : Type u) :
    SetQuotient (indiscreteEquivRel X) ≃ Trunc X :=
  (indiscreteSetQuotientPropTrunc.{u, u} X).equiv (truncPropTrunc.{u, max u 1} X)

/-- For every universe $\mathcal{U} \ge \mathcal{U}_1$ (written $\mathcal{U}^+$), the set
quotient $X / {\approx_{\mathsf{1}}}$ and $\lVert X \rVert$ live in the exact same universe
$\mathcal{U}^+$ and are constructively equivalent. -/
def indiscreteSetQuotient_universe_equiv (X : Type (u + 1)) :
    SetQuotient (indiscreteEquivRel X) ≃ Trunc X :=
  indiscreteSetQuotient_equiv_trunc X

/-- Under $F(\mathcal{U}) = \mathcal{U}_1 \sqcup \mathcal{U}$, both
$X / {\approx_{\mathsf{1}}}$ and `shiftedTruncPropTrunc X` live in `Type (max 1 u)` for every
universe $\mathcal{U}$ (including $\mathcal{U}_0$) and are constructively equivalent. -/
def indiscreteSetQuotient_equiv_shiftedTrunc (X : Type u) :
    SetQuotient (indiscreteEquivRel X) ≃ (shiftedTruncPropTrunc.{u, max u 1} X).Carrier :=
  (indiscreteSetQuotientPropTrunc.{u, max 1 u} X).equiv (shiftedTruncPropTrunc.{u, max u 1} X)

/-- Under $F(\mathcal{V}) = \mathcal{U}_1 \sqcup \mathcal{V}$, the `SetQuotientF` quotient of
$X : \mathcal{U}$ by `indiscreteEquivRel X` yields an axiomatic set quotient whose carrier
lives in `Type (max 1 u)`. -/
def indiscreteSetQuotientFToAbstract (X : Type u) :
    AbstractSetQuotient.{0, u, max 1 u, t} (indiscreteEquivRel X) :=
  setQuotientFToAbstract (indiscreteEquivRel X)
    (fun c ↦ shiftedTruncPropTrunc.{u, max 1 u}
      (HoTTFiber (relClassMap (indiscreteEquivRel X)) c))
    (fun _ ↦ shiftedTruncPropTrunc.{u, max (max u 1 (max 1 u)) t (max 1 u)} _)
    (fun P ↦ shiftedTruncPropTrunc.{u, 0} (Σ x : X, PLift (P x)))

/-- Under $F(\mathcal{V}) = \mathcal{U}_1 \sqcup \mathcal{V}$, the `SetQuotientF` quotient of
$X : \mathcal{U}$ by `indiscreteEquivRel X` lives in the exact same universe `Type (max 1 u)`
as `shiftedTruncPropTrunc X` and is constructively equivalent to it. -/
def indiscreteSetQuotientF_equiv_shiftedTrunc (X : Type u) :
    (indiscreteSetQuotientFToAbstract.{u, max 1 u} X).Carrier ≃
      (shiftedTruncPropTrunc.{u, max 1 u} X).Carrier :=
  (propTrunc_of_abstractSetQuotient (indiscreteSetQuotientFToAbstract.{u, max 1 u} X)).equiv
    (shiftedTruncPropTrunc.{u, max 1 u} X)

/-- Every axiomatic set quotient `Q` with elimination into $\mathcal{U} \sqcup \mathcal{V}^+$ is
constructively equivalent to the effective quotient `SetQuotient R`. -/
def abstractSetQuotientEquivSetQuotient {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, max u (v + 1)} R) :
    Q.Carrier ≃ SetQuotient R :=
  Q.equiv (setQuotientToAbstract.{v, u, w} R)

@[simp]
lemma abstractSetQuotientEquivSetQuotient_eta {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, max u (v + 1)} R) (x : X) :
    abstractSetQuotientEquivSetQuotient Q (Q.eta x) = quotEta R x :=
  Q.equiv_eta (setQuotientToAbstract.{v, u, w} R) x

/-- Effectiveness is automatic for every axiomatic set quotient `Q` with elimination into
$\mathcal{U} \sqcup \mathcal{V}^+$: $x \approx y$ is inhabited iff $\eta(x) = \eta(y)$. -/
theorem abstractSetQuotient_effective {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, max u (v + 1)} R) (x y : X) :
    Nonempty (R.rel x y) ↔ Q.eta x = Q.eta y := by
  let e := abstractSetQuotientEquivSetQuotient Q
  calc Nonempty (R.rel x y) ↔ quotEta R x = quotEta R y := quotEta_effective_iff R x y
    _ ↔ e (Q.eta x) = e (Q.eta y) := by
      rw [abstractSetQuotientEquivSetQuotient_eta, abstractSetQuotientEquivSetQuotient_eta]
    _ ↔ Q.eta x = Q.eta y := ⟨fun h ↦ e.injective h, congrArg e⟩

/-- Automatic effectiveness of an arbitrary axiomatic set quotient `Q`, proved constructively
without Lean's `Trunc` or `Classical.choice` by building propositional truncations from
`Q_ind` via `propTrunc_of_abstractSetQuotient`, constructing the effective quotient
`SetQuotientF R T` via `setQuotientFToAbstract`, and equating `Q.Carrier` with
`SetQuotientF R T`. -/
theorem abstractSetQuotient_effective_from_propTrunc
    {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q_ind : ∀ Z : Type u,
      AbstractSetQuotient.{0, u, w', max (max u (v + 1) w') w} (indiscreteEquivRel Z))
    (Q : AbstractSetQuotient.{v, u, w, max u (v + 1) w'} R) (x y : X) :
    Nonempty (R.rel x y) ↔ Q.eta x = Q.eta y := by
  let trunc : ∀ Z : Type u, PropTrunc.{w', u, max (max u (v + 1) w') w} Z :=
    fun Z ↦ propTrunc_of_abstractSetQuotient (Q_ind Z)
  let T : ∀ c : X → Omega.{v}, PropTrunc.{w', u, w'} (HoTTFiber (relClassMap R) c) :=
    fun c ↦ PropTrunc.restrictElim.{w', u, w', max (max u (v + 1)) w}
      (trunc (HoTTFiber (relClassMap R) c))
  let QF : AbstractSetQuotient.{v, u, max u (v + 1) w', w} R :=
    setQuotientFToAbstract R T
      (fun q ↦ trunc (HoTTFiber (quotEtaF R T) q))
      (fun P ↦ trunc (Σ z : X, PLift (P z)))
  let e : Q.Carrier ≃ SetQuotientF R T := Q.equiv QF
  have hx : e (Q.eta x) = quotEtaF R T x := Q.equiv_eta QF x
  have hy : e (Q.eta y) = quotEtaF R T y := Q.equiv_eta QF y
  calc Nonempty (R.rel x y)
      ↔ quotEtaF R T x = quotEtaF R T y := quotEtaF_effective_iff R T x y
    _ ↔ e (Q.eta x) = e (Q.eta y) := by rw [hx, hy]
    _ ↔ Q.eta x = Q.eta y := ⟨fun h ↦ e.injective h, congrArg e⟩

/-- Automatic effectiveness of any axiomatic set quotient `Q` under `HasSetQuotients` (invoking
`Classical.choice` only to instantiate a truncation family from `HasSetQuotients`). -/
theorem abstractSetQuotient_effective_of_hasSetQuotients
    (hQ : HasSetQuotients.{u, 0, w', max (max u (v + 1) w') w})
    {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, max u (v + 1) w'} R) (x y : X) :
    Nonempty (R.rel x y) ↔ Q.eta x = Q.eta y :=
  abstractSetQuotient_effective_from_propTrunc
    (fun Z ↦ Classical.choice (hQ Z (indiscreteEquivRel Z))) Q x y

/-- Type-level effectiveness: $x \approx y \simeq \mathrm{PLift}(\eta(x) = \eta(y))$ for any
axiomatic set quotient `Q` eliminating into $\mathcal{U} \sqcup \mathcal{V}^+$. -/
noncomputable def abstractSetQuotient_effective_equiv {X : Type u} {R : TypeEquivRel.{v, u} X}
    (Q : AbstractSetQuotient.{v, u, w, max u (v + 1)} R) (x y : X) :
    R.rel x y ≃ PLift (Q.eta x = Q.eta y) :=
  equivOfSubsingleton
    (fun hxy ↦ ⟨Q.eta_respects x y hxy⟩)
    (fun h ↦ ((abstractSetQuotient_effective Q x y).mpr h.down).some)

end AbstractQuotients

/-! ### Section 3.4: Set Replacement -/

section SetReplacementTheory

universe u v w t

/-- Set replacement: for every map $f : X \to Y$ from a $\mathcal{U}$-small type
$X : \mathcal{W}$ to a locally $\mathcal{V}$-small set $Y : \mathcal{T}$, the image
$\mathrm{im}(f)$ is $(\mathcal{U} \sqcup \mathcal{V})$-small. -/
def SetReplacement : Prop :=
  ∀ {X : Type w} {Y : Type t} (f : X → Y),
    Small.{u} X → IsLocallySmall.{v, t} Y → Small.{max u v} (MapImage f)

/-- Existence of small set quotients: every type $X : \mathcal{U}$ and $\mathcal{V}$-valued
equivalence relation $R$ on $X$ admit an axiomatic set quotient with carrier in
$\mathcal{U} \sqcup \mathcal{V}$ and elimination into $\mathcal{T}$. -/
def HasSmallSetQuotients : Prop :=
  ∀ (X : Type u) (R : TypeEquivRel.{v, u} X),
    Nonempty (AbstractSetQuotient.{v, u, max u v, t} R)

/-- `HasSmallSetQuotients` specializes `HasSetQuotients` to carrier universe
$\mathcal{U} \sqcup \mathcal{V}$. -/
lemma hasSmallSetQuotients_iff_hasSetQuotients :
    HasSmallSetQuotients.{u, v, t} ↔ HasSetQuotients.{u, v, max u v, t} :=
  Iff.rfl

/-- Constructively, under $\Omega\text{-}\mathrm{Resizing}_{\mathcal{V}}$
(`OmegaResizingSingle`), every type $X : \mathcal{U}$ and $\mathcal{V}$-valued equivalence
relation $R$ admit a small set quotient in $\mathcal{U} \sqcup \mathcal{V}$. -/
def smallSetQuotient_of_omegaSmallSingle (h : OmegaResizingSingle.{v})
    {X : Type u} (R : TypeEquivRel.{v, u} X) :
    AbstractSetQuotient.{v, u, max u v, t} R :=
  let hOmega : SmallType.{max u v, v + 1} Omega.{v} := SmallType.lift.{v, v + 1, u} h
  let hX : SmallType.{max u v, u} X := SmallType.lift.{u, u, v} (SmallType.refl X)
  let hQuot : SmallType.{max u v, max u (v + 1)} (SetQuotient R) :=
    SmallType.sigma (SmallType.arrow hX hOmega)
      (fun c ↦ SmallType.lift.{u, u, v} (SmallType.refl (Trunc (HoTTFiber (relClassMap R) c))))
  (setQuotientToAbstract.{v, u, max (max u v) t} R).ofEquiv hQuot.2

/-- $\Omega\text{-}\mathrm{Resizing}_{\mathcal{V}}$ implies the existence of small set quotients
for all $X : \mathcal{U}$ and $\mathcal{V}$-valued equivalence relations on $X$. -/
theorem hasSmallSetQuotients_of_omegaResizingSingle (h : OmegaResizingSingleProp.{v}) :
    HasSmallSetQuotients.{u, v, t} := by
  obtain ⟨w⟩ := (nonempty_smallType_iff_small Omega.{v}).mpr h
  intro X R
  exact ⟨smallSetQuotient_of_omegaSmallSingle.{u, v, t} w R⟩

/-- Constructively, a set-replacement witness applied to
$e_\approx : X \to (X \to \Omega_{\mathcal{V}})$ yields a small set quotient in
$\mathcal{U} \sqcup \mathcal{V}$ for arbitrary elimination universe $\mathcal{T}$. -/
def smallSetQuotient_of_setReplacement
    (hSR : ∀ {X' : Type u} {Y' : Type (max u (v + 1))} (f : X' → Y'),
      SmallType.{u, u} X' → LocallySmall.{max u v, max u (v + 1)} Y' →
      SmallType.{max u v, max u (v + 1)} (MapImage f))
    {X : Type u} (R : TypeEquivRel.{v, u} X) :
    AbstractSetQuotient.{v, u, max u v, t} R :=
  let hCodLoc : LocallySmall.{max u v, max u (v + 1)} (X → Omega.{v}) :=
    LocallySmall.pi (fun _ : X ↦ Omega.locallySmall.{v})
  let w : SmallType.{max u v, max u (v + 1)} (SetQuotient R) :=
    hSR (relClassMap R) (SmallType.refl X) hCodLoc
  (setQuotientToAbstract.{v, u, max (max u v) t} R).ofEquiv w.2

/-- `SetReplacement` implies `HasSmallSetQuotients` for every elimination universe
$\mathcal{T}$. -/
theorem hasSmallSetQuotients_of_setReplacement
    (hSR : SetReplacement.{u, max u v, u, max u (v + 1)}) :
    HasSmallSetQuotients.{u, v, t} := by
  intro X R
  have hCodLoc : IsLocallySmall.{max u v, max u (v + 1)} (X → Omega.{v}) :=
    (LocallySmall.pi (fun _ : X ↦ Omega.locallySmall.{v})).isLocallySmall
  have hXSmall : Small.{u} X :=
    (nonempty_smallType_iff_small X).mp ⟨SmallType.refl X⟩
  have hImgSmall : Small.{max u v} (SetQuotient R) :=
    hSR (relClassMap R) hXSmall hCodLoc
  obtain ⟨w⟩ := (nonempty_smallType_iff_small (SetQuotient R)).mpr hImgSmall
  exact ⟨(setQuotientToAbstract.{v, u, max (max u v) t} R).ofEquiv w.2⟩

/-- The $\mathcal{V}$-valued kernel equivalence relation $(x \approx x') :\equiv (f'(x)
=_{\mathcal{V}} f'(x'))$ induced by a map $f' : X' \to Y$ into a locally $\mathcal{V}$-small set
$Y$. -/
def kernelEquivRelOfLocallySmall {X' : Type u} {Y : Type t} (f' : X' → Y)
    (hY : LocallySmall.{v, t} Y) : TypeEquivRel.{v, u} X' where
  rel x₁ x₂ := (hY (f' x₁) (f' x₂)).1
  subsingleton x₁ x₂ := (hY (f' x₁) (f' x₂)).2.subsingleton
  refl x := (hY (f' x) (f' x)).2.symm ⟨⟨rfl⟩⟩
  symm h := (hY _ _).2.symm ⟨⟨((hY _ _).2 h).down.down.symm⟩⟩
  trans h₁ h₂ :=
    (hY _ _).2.symm ⟨⟨((hY _ _).2 h₁).down.down.trans ((hY _ _).2 h₂).down.down⟩⟩

lemma kernelEquivRelOfLocallySmall_eq {X' : Type u} {Y : Type t} (f' : X' → Y)
    (hY : LocallySmall.{v, t} Y) {x₁ x₂ : X'}
    (h : (kernelEquivRelOfLocallySmall f' hY).rel x₁ x₂) : f' x₁ = f' x₂ :=
  ((hY (f' x₁) (f' x₂)).2 h).down.down

/-- Construct a witness of `(kernelEquivRelOfLocallySmall f' hY).rel x₁ x₂` from
$f'(x_1) = f'(x_2)$. -/
def kernelEquivRelOfLocallySmall_of_eq {X' : Type u} {Y : Type t} (f' : X' → Y)
    (hY : LocallySmall.{v, t} Y) {x₁ x₂ : X'} (h : f' x₁ = f' x₂) :
    (kernelEquivRelOfLocallySmall f' hY).rel x₁ x₂ :=
  (hY (f' x₁) (f' x₂)).2.symm ⟨⟨h⟩⟩

/-- Given $f : X \to Y$ with $X' \simeq X$ and locally $\mathcal{V}$-small $Y$, any axiomatic
set quotient `Q` of $X'$ by the kernel relation $f'(x) =_{\mathcal{V}} f'(x')$ eliminating into
$\mathcal{W} \sqcup \mathcal{T}$ is constructively equivalent to $\mathrm{im}(f)$. -/
def abstractSetQuotientKernelEquivMapImage {X : Type w} {Y : Type t} (f : X → Y)
    (hX : SmallType.{u, w} X) (hY : LocallySmall.{v, t} Y)
    (Q : AbstractSetQuotient.{v, u, max u v, max w t}
      (kernelEquivRelOfLocallySmall (f ∘ hX.2) hY)) :
    Q.Carrier ≃ MapImage f :=
  let hResp : RespectsEquivRel (kernelEquivRelOfLocallySmall (f ∘ hX.2) hY)
      (corestriction f ∘ hX.2) :=
    fun _ _ hRel ↦ MapImage.ext (kernelEquivRelOfLocallySmall_eq (f ∘ hX.2) hY hRel)
  let toImg : Q.Carrier → MapImage f := Q.desc' (corestriction f ∘ hX.2) hResp
  let fromImg : MapImage f → Q.Carrier := fun ⟨_, hFib⟩ ↦
    Trunc.lift (fun s : HoTTFiber f _ ↦ Q.eta (hX.2.symm s.1))
      (fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦
        Q.eta_respects (hX.2.symm x₁) (hX.2.symm x₂)
          (kernelEquivRelOfLocallySmall_of_eq (f ∘ hX.2) hY (by
            simp only [Function.comp_apply, Equiv.apply_symm_apply]
            exact hx₁.trans hx₂.symm)))
      hFib
  { toFun := toImg
    invFun := fromImg
    left_inv := fun q ↦
      Q.indProp (fun q' ↦ fromImg (toImg q') = q')
        (fun x' ↦ by
          have hTo : toImg (Q.eta x') = corestriction f (hX.2 x') :=
            Q.desc'_eta (corestriction f ∘ hX.2) hResp x'
          rw [hTo]
          change Q.eta (hX.2.symm (hX.2 x')) = Q.eta x'
          rw [Equiv.symm_apply_apply])
        q
    right_inv := fun ⟨y, hFib⟩ ↦
      truncIndProp (P := fun h : Trunc (HoTTFiber f y) ↦ toImg (fromImg ⟨y, h⟩) = ⟨y, h⟩)
        (fun ⟨x, hx⟩ ↦ by
          change toImg (Q.eta (hX.2.symm x)) = ⟨y, Trunc.mk ⟨x, hx⟩⟩
          have hTo : toImg (Q.eta (hX.2.symm x)) = corestriction f (hX.2 (hX.2.symm x)) :=
            Q.desc'_eta (corestriction f ∘ hX.2) hResp (hX.2.symm x)
          rw [hTo, Equiv.apply_symm_apply]
          exact MapImage.ext hx)
        hFib }

/-- Small set quotients constructively yield $(\mathcal{U} \sqcup \mathcal{V})$-smallness of
$\mathrm{im}(f)$ for any map $f : X \to Y$ from a $\mathcal{U}$-small type to a locally
$\mathcal{V}$-small set. -/
def setReplacement_of_smallSetQuotient
    (hQ : ∀ (X' : Type u) (R : TypeEquivRel.{v, u} X'),
      AbstractSetQuotient.{v, u, max u v, max w t} R)
    {X : Type w} {Y : Type t} (f : X → Y)
    (hX : SmallType.{u, w} X) (hY : LocallySmall.{v, t} Y) :
    SmallType.{max u v, max w t} (MapImage f) :=
  let R := kernelEquivRelOfLocallySmall (f ∘ hX.2) hY
  let Q := hQ hX.1 R
  ⟨Q.Carrier, abstractSetQuotientKernelEquivMapImage f hX hY Q⟩

/-- `HasSmallSetQuotients` implies `SetReplacement`. -/
theorem setReplacement_of_hasSmallSetQuotients
    (hQ : HasSmallSetQuotients.{u, v, max w t}) :
    SetReplacement.{u, v, w, t} := by
  intro X Y f hX hY
  obtain ⟨wX⟩ := (nonempty_smallType_iff_small X).mpr hX
  have hYLoc : LocallySmall.{v, t} Y :=
    fun y₁ y₂ ↦ ((nonempty_smallType_iff_small _).mpr (hY y₁ y₂)).some
  let R := kernelEquivRelOfLocallySmall (f ∘ wX.2) hYLoc
  obtain ⟨Q⟩ := hQ wX.1 R
  exact (nonempty_smallType_iff_small (MapImage f)).mp
    ⟨⟨Q.Carrier, abstractSetQuotientKernelEquivMapImage f wX hYLoc Q⟩⟩

/-- Set replacement is logically equivalent to the existence of small set quotients (with
matching universe parameters at $(\mathcal{U}, \mathcal{U} \sqcup \mathcal{V})$ and elimination
into $(\mathcal{U} \sqcup \mathcal{V})^+$). -/
theorem setReplacement_iff_hasSmallSetQuotients :
    SetReplacement.{u, max u v, u, max u v + 1} ↔
      HasSmallSetQuotients.{u, max u v, max u v + 1} :=
  ⟨hasSmallSetQuotients_of_setReplacement.{u, max u v, max u v + 1},
    setReplacement_of_hasSmallSetQuotients.{u, max u v, u, max u v + 1}⟩

/-- Single-universe specialization ($\mathcal{U} = \mathcal{V}$): set replacement in
$\mathcal{U}$ is logically equivalent to the existence of small set quotients in
$\mathcal{U}$. -/
theorem setReplacement_single_iff_hasSmallSetQuotients :
    SetReplacement.{u, u, u, u + 1} ↔ HasSmallSetQuotients.{u, u, u + 1} :=
  setReplacement_iff_hasSmallSetQuotients.{u, u}

end SetReplacementTheory

end Papers.arxiv_2111_00482

end

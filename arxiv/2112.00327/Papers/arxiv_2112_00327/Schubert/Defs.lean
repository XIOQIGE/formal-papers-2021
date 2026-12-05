module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import Mathlib.Order.ULift
public import Papers.arxiv_2112_00327.Bruhat.Functorial
public import Papers.arxiv_2112_00327.BruhatOrder.Basic

/-!
# Shared $(\omega + 1)$ and $\mathbb{N}$ Specializations for Schubert Cell Closures

This module provides the universe-polymorphic $(\omega + 1)$ index type
`OmegaPlusOne.{u} := ULift.{u} (WithTop ℕ)`, its successor subtype `NatIdx.{u}` canonically
order-isomorphic to `0`-indexed `ℕ` via `natIdxOrderIso : NatIdx.{u} ≃o ℕ`, the induced group
isomorphism `permNatIdxEquiv : Equiv.Perm ℕ ≃* Equiv.Perm NatIdx.{u}`, and abbreviations for
$\mathrm{GL}_{\mathbb{N}}$, $B_{\mathbb{N}}$, $B \sigma B$, $\mathrm{sh}(B \sigma B)$,
$\overline{B \sigma B}$, and $\mathrm{sh}(B \sigma B) / B$ used throughout Section 10 of
Nathaniel Gallup, *Well-Ordered Flag Spaces as Functors of Points* (`arXiv:2112.00327v1`) under
standard Lean axioms.

## Main declarations

* `OmegaPlusOne`, `NatIdx`, `natIdxOrderIso`, `permNatIdxEquiv`: universe-lifted $(\omega + 1)$
  and its successor subtype $(\omega + 1)_s \simeq_o \mathbb{N}$, with permutation transport.
* `glNatGroupFunctor`, `glNatFunctor`, `borelNatGroupFunctor`, `borelNatSubfunctor`:
  $\mathrm{GL}_{\mathbb{N}}$ and $B_{\mathbb{N}}$ as $k$-functors over `k : Type u`.
* `bruhatCellNat`, `fppfBruhatCellNat`, `bruhatClosureNat`, `flagOrbitNat`,
  `schubertQuotientCellNat`, `naiveQuotientCellNat`, `schubertSubfunctorNat`: $B \sigma B$,
  $\mathrm{sh}(B \sigma B)$, $\overline{B \sigma B}$,
  $\mathcal{F}_{\omega + 1} \cong \mathrm{GL}_{\mathbb{N}} / B$,
  $X^\circ_\sigma \cong \mathrm{sh}(B \sigma B) / B$, $(B \sigma B) / B$, and
  $\overline{\mathrm{sh}(B \sigma B) / B}$.

## Source correspondence

* Section 10 (`AG_Paper.tex`, lines 2431–2438 & 2730–2733): notation $B := B_{\mathbb{N}}$,
  $B \sigma B$, $\mathrm{sh}(B \sigma B)$, $\overline{B \sigma B}$, and
  $\overline{\mathrm{sh}(B \sigma B) / B} \subseteq \mathrm{GL}_{\mathbb{N}} / B$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00327

open _root_.CategoryTheory _root_.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

/-- Universe-polymorphic $(\omega + 1)$ well-ordered set `ULift.{u} (WithTop ℕ)`. -/
def OmegaPlusOne : Type u := ULift.{u} (WithTop ℕ)

instance instLinearOrderOmegaPlusOne : LinearOrder OmegaPlusOne.{u} :=
  inferInstanceAs (LinearOrder (ULift.{u} (WithTop ℕ)))

instance instWellFoundedLTOmegaPlusOne : WellFoundedLT OmegaPlusOne.{u} :=
  inferInstanceAs (WellFoundedLT (ULift.{u} (WithTop ℕ)))

instance instOrderBotOmegaPlusOne : OrderBot OmegaPlusOne.{u} where
  bot := (ULift.up ⊥ : ULift.{u} (WithTop ℕ))
  bot_le x := bot_le (a := (x : ULift.{u} (WithTop ℕ)).down)

instance instOrderTopOmegaPlusOne : OrderTop OmegaPlusOne.{u} where
  top := (ULift.up ⊤ : ULift.{u} (WithTop ℕ))
  le_top x := le_top (a := (x : ULift.{u} (WithTop ℕ)).down)

/-- Order isomorphism `OmegaPlusOne.{u} ≃o WithTop ℕ`. -/
def omegaPlusOneOrderIso : OmegaPlusOne.{u} ≃o WithTop ℕ where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

theorem covBy_omegaPlusOne_iff {x y : OmegaPlusOne.{u}} :
    x ⋖ y ↔ x.down ⋖ y.down :=
  ⟨fun h ↦ ⟨h.lt, fun {_} hxz hzy ↦ @h.2 (ULift.up _) hxz hzy⟩,
   fun h ↦ ⟨h.lt, fun {_} hxz hzy ↦ h.2 hxz hzy⟩⟩

theorem isSuccessorElem_omegaPlusOne_iff {y : OmegaPlusOne.{u}} :
    Order.IsSuccessorElem y ↔ Order.IsSuccessorElem y.down :=
  ⟨fun ⟨x, h⟩ ↦ ⟨x.down, covBy_omegaPlusOne_iff.mp h⟩,
   fun ⟨x, h⟩ ↦ ⟨ULift.up x, covBy_omegaPlusOne_iff.mpr h⟩⟩

/-- Successor subtype $(\omega + 1)_s$ in `Type u`. -/
abbrev NatIdx : Type u := Order.SuccessorSubtype OmegaPlusOne.{u}

/-- Order isomorphism `NatIdx.{u} ≃o Order.SuccessorSubtype (WithTop ℕ)`. -/
def natIdxToWithTopSuccessor : NatIdx.{u} ≃o Order.SuccessorSubtype (WithTop ℕ) where
  toFun q := ⟨q.1.down, isSuccessorElem_omegaPlusOne_iff.mp q.2⟩
  invFun q := ⟨ULift.up q.1, isSuccessorElem_omegaPlusOne_iff.mpr q.2⟩
  left_inv q := by cases q; rfl
  right_inv q := by cases q; rfl
  map_rel_iff' := Iff.rfl

/-- Canonical order isomorphism `NatIdx.{u} ≃o ℕ` identifying $(\omega + 1)_s$ with `0`-indexed
`ℕ` via `((n + 1 : ℕ) : WithTop ℕ) ↔ n`. -/
def natIdxOrderIso : NatIdx.{u} ≃o ℕ :=
  natIdxToWithTopSuccessor.trans Order.withTopNatSuccessorOrderIso

/-- Canonical multiplicative isomorphism `Equiv.Perm ℕ ≃* Equiv.Perm NatIdx.{u}` induced by
`natIdxOrderIso.symm`. -/
def permNatIdxEquiv : _root_.Equiv.Perm ℕ ≃* _root_.Equiv.Perm NatIdx.{u} where
  toEquiv := Equiv.permCongr natIdxOrderIso.symm.toEquiv
  map_mul' σ τ := by
    ext i
    simp [Equiv.permCongr_apply]

@[simp, grind =] theorem natIdxOrderIso_permNatIdxEquiv_apply (σ : _root_.Equiv.Perm ℕ)
    (i : NatIdx.{u}) :
    natIdxOrderIso.{u} (permNatIdxEquiv.{u} σ i) = σ (natIdxOrderIso.{u} i) := by
  simp [permNatIdxEquiv, Equiv.permCongr_apply]

@[simp, grind =] theorem permNatIdxEquiv_apply_symm (σ : _root_.Equiv.Perm ℕ) (n : ℕ) :
    permNatIdxEquiv.{u} σ (natIdxOrderIso.{u}.symm n) = natIdxOrderIso.{u}.symm (σ n) := by
  simp [permNatIdxEquiv, Equiv.permCongr_apply]

theorem permNatIdxEquiv_symm_permNatIdxEquiv (σ : _root_.Equiv.Perm ℕ) :
    permNatIdxEquiv.{u}.symm (permNatIdxEquiv.{u} σ) = σ :=
  permNatIdxEquiv.{u}.symm_apply_apply σ

variable (k : Type u) [CommRing k]

/-- The infinite general linear $k$-group functor $\mathrm{GL}_{\mathbb{N}}$. -/
noncomputable abbrev glNatGroupFunctor : KGroupFunctor k :=
  generalLinearGroupFunctor k NatIdx.{u}

/-- Underlying $k$-functor of $\mathrm{GL}_{\mathbb{N}}$. -/
noncomputable abbrev glNatFunctor : KFunctor k :=
  (glNatGroupFunctor k).toKFunctor

/-- The upper-triangular Borel $k$-group functor $B := B_{\mathbb{N}} \subseteq
\mathrm{GL}_{\mathbb{N}}$. -/
noncomputable abbrev borelNatGroupFunctor : KGroupFunctor k :=
  upperTriangularGroupFunctor k NatIdx.{u}

/-- $B_{\mathbb{N}}$ as a closed subfunctor of $\mathrm{GL}_{\mathbb{N}}$. -/
noncomputable abbrev borelNatSubfunctor : Subfunctor (glNatFunctor k) :=
  upperTriangularSubfunctor k NatIdx.{u}

/-- Naive Bruhat double-coset subfunctor $B \sigma B \subseteq \mathrm{GL}_{\mathbb{N}}$ indexed by
$\sigma \in \mathrm{Perm}(\mathbb{N})$. -/
noncomputable def bruhatCellNat (σ : _root_.Equiv.Perm ℕ) : Subfunctor (glNatFunctor k) :=
  bruhatDoubleCosetSubfunctor k OmegaPlusOne.{u} (permNatIdxEquiv.{u} σ)

theorem bruhatCellNat_def (σ : _root_.Equiv.Perm ℕ) :
    bruhatCellNat k σ =
      bruhatDoubleCosetSubfunctor k OmegaPlusOne.{u} (permNatIdxEquiv.{u} σ) := rfl

/-- Sheafified Bruhat double-coset subfunctor $\mathrm{sh}(B \sigma B) \subseteq
\mathrm{GL}_{\mathbb{N}}$. -/
noncomputable def fppfBruhatCellNat (σ : _root_.Equiv.Perm ℕ) : Subfunctor (glNatFunctor k) :=
  fppfBruhatDoubleCosetSubfunctor k OmegaPlusOne.{u} (permNatIdxEquiv.{u} σ)

theorem fppfBruhatCellNat_def (σ : _root_.Equiv.Perm ℕ) :
    fppfBruhatCellNat k σ =
      fppfBruhatDoubleCosetSubfunctor k OmegaPlusOne.{u} (permNatIdxEquiv.{u} σ) := rfl

/-- Closure $\overline{B \sigma B} \subseteq \mathrm{GL}_{\mathbb{N}}$ of a Bruhat double coset. -/
noncomputable def bruhatClosureNat (σ : _root_.Equiv.Perm ℕ) : Subfunctor (glNatFunctor k) :=
  subfunctorClosure (bruhatCellNat k σ)

theorem bruhatClosureNat_def (σ : _root_.Equiv.Perm ℕ) :
    bruhatClosureNat k σ = subfunctorClosure (bruhatCellNat k σ) := rfl

/-- Standard-flag fppf orbit $\mathcal{F}_{\omega + 1} \cong \mathrm{GL}_{\mathbb{N}} / B$. -/
noncomputable abbrev flagOrbitNat : Subfunctor (flagFunctor k OmegaPlusOne.{u}) :=
  fppfStandardFlagOrbit k OmegaPlusOne.{u}

/-- Quotient projection $\pi : \mathrm{GL}_{\mathbb{N}} \to \mathcal{F}_{\omega + 1} \cong
\mathrm{GL}_{\mathbb{N}} / B$. -/
noncomputable def glNatQuotientMap : glNatFunctor k ⟶ (flagOrbitNat k).toFunctor :=
  (glFlagAction k OmegaPlusOne.{u}).toFppfOrbit (standardFlagBasePoint k OmegaPlusOne.{u})

/-- Quotient Schubert cell $\mathrm{sh}(B \sigma B) / B \subseteq \mathrm{GL}_{\mathbb{N}} / B$,
viewed as a subfunctor of `(flagOrbitNat k).toFunctor` via pullback along `(flagOrbitNat k).ι`. -/
noncomputable def schubertQuotientCellNat (σ : _root_.Equiv.Perm ℕ) :
    Subfunctor (flagOrbitNat k).toFunctor :=
  (schubertCellSubfunctor k OmegaPlusOne.{u} (permNatIdxEquiv.{u} σ)).preimage (flagOrbitNat k).ι

theorem schubertQuotientCellNat_def (σ : _root_.Equiv.Perm ℕ) :
    schubertQuotientCellNat k σ =
      (schubertCellSubfunctor k OmegaPlusOne.{u} (permNatIdxEquiv.{u} σ)).preimage
        (flagOrbitNat k).ι := rfl

/-- Naive quotient cell $(B \sigma B) / B \subseteq \mathrm{GL}_{\mathbb{N}} / B$, i.e. the
image of $B \sigma B$ under the quotient morphism `glNatQuotientMap k`. -/
noncomputable def naiveQuotientCellNat (σ : _root_.Equiv.Perm ℕ) :
    Subfunctor (flagOrbitNat k).toFunctor :=
  Subfunctor.range ((bruhatCellNat k σ).ι ≫ glNatQuotientMap k)

theorem naiveQuotientCellNat_def (σ : _root_.Equiv.Perm ℕ) :
    naiveQuotientCellNat k σ = Subfunctor.range ((bruhatCellNat k σ).ι ≫ glNatQuotientMap k) := rfl

/-- The *Schubert subfunctor* $\overline{\mathrm{sh}(B \sigma B) / B} \subseteq
\mathrm{GL}_{\mathbb{N}} / B$. -/
noncomputable def schubertSubfunctorNat (σ : _root_.Equiv.Perm ℕ) :
    Subfunctor (flagOrbitNat k).toFunctor :=
  subfunctorClosure (schubertQuotientCellNat k σ)

theorem schubertSubfunctorNat_def (σ : _root_.Equiv.Perm ℕ) :
    schubertSubfunctorNat k σ = subfunctorClosure (schubertQuotientCellNat k σ) := rfl

end AlgebraicGeometry

end Papers.arxiv_2112_00327

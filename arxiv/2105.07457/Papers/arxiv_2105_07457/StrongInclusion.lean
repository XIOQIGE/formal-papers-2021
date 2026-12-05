module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Curi, "Constructive Strong
   Regularity and the extension property of a compactification", arXiv:2105.07457 (Ann. Pure
   Appl. Logic, 2023, DOI: https://doi.org/10.1016/j.apal.2022.103154),
   https://arxiv.org/abs/2105.07457. Original paper copyright (c) 2021-2023 Giovanni Curi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2105_07457.BaseMaps
public import Papers.arxiv_2105_07457.InterpolativeRelation

/-!
# Strong Inclusions and Round Ideals

Formalization of Section 4 (`main.tex`, lines 489--591,
661--675, 745--755, 819--821) of Giovanni Curi, *Constructive Strong Regularity and the extension
property of a compactification*, `arXiv:2105.07457`: strong inclusions on
pseudocomplemented distributive lattices (`Papers.arxiv_2105_07457.Order.PcdLattice`), inductive
strong inclusions, the compact regular frame of round ideals, compact regular representation,
family-generated strong inclusions, explicit single-map characterization, and the
least ambient extension `\overline{\lhd}`.

## Main declarations and source correspondence

- `main.tex` (`arXiv:2105.07457`):
  - Pcd-lattice well-inside, strong inclusions, compatibility, and `\prec_0'` (lines 489--520):
    `Papers.arxiv_2105_07457.Order.PcdLattice.RatherBelow`,
    `Papers.arxiv_2105_07457.Order.SubpcdLattice.ratherBelow_iff`,
    `Papers.arxiv_2105_07457.Order.IsStrongInclusion`,
    `Papers.arxiv_2105_07457.Order.StrongInclusion`,
    `Papers.arxiv_2105_07457.Order.SubpcdLattice.IsCompatible` (bundling
    `Papers.arxiv_2105_07457.FormalTopology.IsSuplatticeBase (P : Set L)` and compatibility),
    `Papers.arxiv_2105_07457.Order.PcdLattice.strongInclusionLargestInterp`,
`Papers.arxiv_2105_07457.Order.PcdLattice.largestInterpolative_ratherBelow_eq_strongRatherBelowOn`
  - Lemma `\label{idsi}` and least strong inclusion (lines 524--550):
    `Papers.arxiv_2105_07457.Order.StrongInclusionGen`,
    `Papers.arxiv_2105_07457.Order.strongInclusionGen_le_of_closed`,
    `Papers.arxiv_2105_07457.Order.strongInclusionGen_le_ratherBelow`,
    `Papers.arxiv_2105_07457.Order.isInterpolative_strongInclusionGen`,
    `Papers.arxiv_2105_07457.Order.StrongInclusion.inductive`,
    `Papers.arxiv_2105_07457.Order.strongInclusionGen_bot_iff`,
    `Papers.arxiv_2105_07457.Order.StrongInclusion.instOrderBot`.
  - Round ideals and Lemma `\label{representation}` (lines 553--591):
    `Papers.arxiv_2105_07457.Order.RoundIdeal`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.instCompleteLattice`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.instFrame`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.principal`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.isCompactElement_top`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.ratherBelow_principal_of_rel`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.isRegularFrame`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.mem_iff_compl_sup_sSup_eq_top`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.projFrameHom`,
    `Papers.arxiv_2105_07457.Order.RoundIdeal.orderIsoOfIsCompactOfIsRegular`.
  - Lemma `\label{siF}` (lines 661--675):
    `Papers.arxiv_2105_07457.Order.SubpcdLattice.familyGenSet`,
    `Papers.arxiv_2105_07457.Order.SubpcdLattice.familyClosure`,
    `Papers.arxiv_2105_07457.Order.StrongInclusion.familyRel`,
    `Papers.arxiv_2105_07457.Order.StrongInclusion.ofFamily`.
  - Lemma `\label{si_explicitdefinition}` (lines 745--755):
    `Papers.arxiv_2105_07457.Order.StrongInclusion.ofSingleMap`,
    `Papers.arxiv_2105_07457.Order.StrongInclusion.ofSingleMap_iff` (omits the redundant
    `*-preserving` hypothesis on `f` via three-step interpolation on `B_M`).
  - Ambient extension `\overline{\lhd}` (lines 819--821):
    `Papers.arxiv_2105_07457.Order.StrongInclusion.extRel`,
    `Papers.arxiv_2105_07457.Order.StrongInclusion.extension`,
    `Papers.arxiv_2105_07457.Order.StrongInclusion.IsFiner`,
    `Papers.arxiv_2105_07457.Order.StrongInclusion.isFiner_iff_ratherBelow_map_le_extRel`.
  - Witnesses: positive and separation witnesses on `Bool`, `Bool × Bool`, and
    `TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)` (`Papers.arxiv_2105_07457.Order.*`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_07457
open _root_.FormalTopology _root_.Order

namespace Order

/-! ### Part 1: Pcd-lattice well-inside and strong inclusions -/

namespace PcdLattice

section BasicLemmas

variable {P : Type*} [PcdLattice P]

private lemma inf_compl_eq_bot' (a : P) : a ⊓ aᶜ = ⊥ := by
  rw [inf_comm]
  exact (le_compl_iff_disjoint_left aᶜ a).mp le_rfl

private lemma compl_inf_eq_bot' (a : P) : aᶜ ⊓ a = ⊥ :=
  (le_compl_iff_disjoint_left aᶜ a).mp le_rfl

private lemma le_compl_compl' (a : P) : a ≤ aᶜᶜ :=
  (le_compl_iff_disjoint_left a aᶜ).mpr (inf_compl_eq_bot' a)

private lemma compl_anti' {a b : P} (h : a ≤ b) : bᶜ ≤ aᶜ :=
  (le_compl_iff_disjoint_left bᶜ a).mpr <| le_bot_iff.mp <|
    (inf_le_inf_left bᶜ h).trans (compl_inf_eq_bot' b).le

private lemma compl_bot' : (⊥ : P)ᶜ = ⊤ :=
  top_unique ((le_compl_iff_disjoint_left (⊤ : P) ⊥).mpr (inf_bot_eq ⊤))

private lemma compl_top' : (⊤ : P)ᶜ = ⊥ :=
  le_bot_iff.mp ((inf_top_eq (⊤ : P)ᶜ).symm.trans (compl_inf_eq_bot' ⊤)).le

private lemma compl_sup' (a b : P) : (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ := by
  refine le_antisymm ?_ ?_
  · exact le_inf (compl_anti' le_sup_left) (compl_anti' le_sup_right)
  · refine (le_compl_iff_disjoint_left (aᶜ ⊓ bᶜ) (a ⊔ b)).mpr ?_
    rw [inf_sup_left]
    have h1 : (aᶜ ⊓ bᶜ) ⊓ a = ⊥ := by
      rw [inf_right_comm, compl_inf_eq_bot', bot_inf_eq]
    have h2 : (aᶜ ⊓ bᶜ) ⊓ b = ⊥ := by
      rw [inf_assoc, compl_inf_eq_bot', inf_bot_eq]
    rw [h1, h2, sup_idem]

/-- The well-inside (rather-below) relation `aᶜ ⊔ b = ⊤` on a pcd-lattice `P`. -/
def RatherBelow (a b : P) : Prop := aᶜ ⊔ b = ⊤
/-- Definitional equation for `Order.PcdLattice.RatherBelow`. -/
theorem ratherBelow_def (a b : P) : RatherBelow a b = (aᶜ ⊔ b = ⊤) := rfl
@[simp, grind =] theorem ratherBelow_iff {a b : P} : RatherBelow a b ↔ aᶜ ⊔ b = ⊤ := Iff.rfl

/-- If `RatherBelow a b`, then `aᶜᶜ ≤ b`. -/
theorem RatherBelow.le_compl_compl {a b : P} (h : RatherBelow a b) : aᶜᶜ ≤ b := by
  rw [ratherBelow_iff] at h
  calc aᶜᶜ = aᶜᶜ ⊓ ⊤ := (inf_top_eq _).symm
    _ = aᶜᶜ ⊓ (aᶜ ⊔ b) := by rw [h]
    _ = (aᶜᶜ ⊓ aᶜ) ⊔ (aᶜᶜ ⊓ b) := inf_sup_left _ _ _
    _ = ⊥ ⊔ (aᶜᶜ ⊓ b) := by rw [inf_comm aᶜᶜ aᶜ, inf_compl_eq_bot' aᶜ]
    _ = aᶜᶜ ⊓ b := bot_sup_eq _
    _ ≤ b := inf_le_right

/-- If `RatherBelow a b`, then `a ≤ b`. -/
theorem RatherBelow.le {a b : P} (h : RatherBelow a b) : a ≤ b :=
  (le_compl_compl' a).trans h.le_compl_compl

/-- In any pcd-lattice, `⊥` is rather below every element. -/
theorem bot_ratherBelow (a : P) : RatherBelow ⊥ a := by
  rw [ratherBelow_iff, compl_bot', top_sup_eq]

/-- In any pcd-lattice, every element is rather below `⊤`. -/
theorem ratherBelow_top (a : P) : RatherBelow a ⊤ := by
  rw [ratherBelow_iff, sup_top_eq]

/-- `PcdLattice.RatherBelow` is antitone on the left and monotone on the right. -/
theorem RatherBelow.mono {x a b y : P} (hx : x ≤ a) (hab : RatherBelow a b) (hy : b ≤ y) :
    RatherBelow x y :=
  top_unique (hab.symm.le.trans (sup_le_sup (compl_anti' hx) hy))

/-- Pseudocomplementation reverses `PcdLattice.RatherBelow`. -/
theorem RatherBelow.compl {a b : P} (h : RatherBelow b a) : RatherBelow aᶜ bᶜ := by
  rw [ratherBelow_iff] at h ⊢
  exact top_unique (h.symm.le.trans (sup_le le_sup_right ((le_compl_compl' a).trans le_sup_left)))

/-- Binary joins on the left preserve `PcdLattice.RatherBelow`. -/
theorem RatherBelow.sup_left {a₁ a₂ b : P} (h₁ : RatherBelow a₁ b) (h₂ : RatherBelow a₂ b) :
    RatherBelow (a₁ ⊔ a₂) b := by
  rw [ratherBelow_iff] at h₁ h₂ ⊢; rw [compl_sup', sup_inf_right, h₁, h₂, top_inf_eq]

/-- Binary meets on the right preserve `PcdLattice.RatherBelow`. -/
theorem RatherBelow.inf_right {a b₁ b₂ : P} (h₁ : RatherBelow a b₁) (h₂ : RatherBelow a b₂) :
    RatherBelow a (b₁ ⊓ b₂) := by
  rw [ratherBelow_iff] at h₁ h₂ ⊢; rw [sup_inf_left, h₁, h₂, top_inf_eq]

end BasicLemmas
end PcdLattice

namespace SubpcdLattice

/-- On a `SubpcdLattice L`, `PcdLattice.RatherBelow a b` coincides with ambient
`Order.RatherBelow (a : L) (b : L)`. -/
theorem ratherBelow_iff {L : Type*} [Order.Frame L] {P : SubpcdLattice L} {a b : P} :
    PcdLattice.RatherBelow a b ↔ Order.RatherBelow (a : L) (b : L) := by
  rw [PcdLattice.ratherBelow_iff, Order.ratherBelow_iff, ← Subtype.coe_inj, val_sup,
    val_compl, val_top]

end SubpcdLattice

section StrongInclusionDefs
variable {P : Type*} [PcdLattice P]

/-- Predicate characterizing when a binary relation `lhd : P → P → Prop` on a pcd-lattice `P` is
a *strong inclusion*: it contains `(⊥, ⊥)` and `(⊤, ⊤)`, is antitone-monotone (`x ≤ a`,
`lhd a b`, `b ≤ y` implies `lhd x y`), closed under binary meets on the right, binary joins on
the left, and pseudocomplementation (`lhd a b → lhd bᶜ aᶜ`), refines `PcdLattice.RatherBelow`,
and is interpolative. -/
def IsStrongInclusion (lhd : P → P → Prop) : Prop :=
  (lhd ⊥ ⊥ ∧ lhd ⊤ ⊤) ∧
    (∀ ⦃x a b y : P⦄, x ≤ a → lhd a b → b ≤ y → lhd x y) ∧
    (∀ ⦃x a b : P⦄, lhd x a → lhd x b → lhd x (a ⊓ b)) ∧
    (∀ ⦃x y a : P⦄, lhd x a → lhd y a → lhd (x ⊔ y) a) ∧
    (∀ ⦃a b : P⦄, lhd a b → lhd bᶜ aᶜ) ∧
    (lhd ≤ PcdLattice.RatherBelow) ∧ IsInterpolative lhd

/-- Definitional equation for `Order.IsStrongInclusion`. -/
theorem isStrongInclusion_def (lhd : P → P → Prop) :
    IsStrongInclusion lhd =
      ((lhd ⊥ ⊥ ∧ lhd ⊤ ⊤) ∧
        (∀ ⦃x a b y : P⦄, x ≤ a → lhd a b → b ≤ y → lhd x y) ∧
        (∀ ⦃x a b : P⦄, lhd x a → lhd x b → lhd x (a ⊓ b)) ∧
        (∀ ⦃x y a : P⦄, lhd x a → lhd y a → lhd (x ⊔ y) a) ∧
        (∀ ⦃a b : P⦄, lhd a b → lhd bᶜ aᶜ) ∧
        (lhd ≤ PcdLattice.RatherBelow) ∧ IsInterpolative lhd) := rfl

@[simp, grind =] theorem isStrongInclusion_iff {lhd : P → P → Prop} :
    IsStrongInclusion lhd ↔
      (lhd ⊥ ⊥ ∧ lhd ⊤ ⊤) ∧
        (∀ ⦃x a b y : P⦄, x ≤ a → lhd a b → b ≤ y → lhd x y) ∧
        (∀ ⦃x a b : P⦄, lhd x a → lhd x b → lhd x (a ⊓ b)) ∧
        (∀ ⦃x y a : P⦄, lhd x a → lhd y a → lhd (x ⊔ y) a) ∧
        (∀ ⦃a b : P⦄, lhd a b → lhd bᶜ aᶜ) ∧
        (lhd ≤ PcdLattice.RatherBelow) ∧ IsInterpolative lhd := Iff.rfl

end StrongInclusionDefs

/-- A *strong inclusion* on a pseudocomplemented distributive lattice `P`. -/
@[ext]
structure StrongInclusion (P : Type*) [PcdLattice P] where
  /-- The underlying binary relation on `P`. -/
  rel : P → P → Prop
  /-- Proof that `rel` satisfies the seven strong-inclusion axioms. -/
  isStrongInclusion : IsStrongInclusion rel

namespace StrongInclusion
section Basic
variable {P : Type*} [PcdLattice P]

/-- Coercion of a `StrongInclusion P` to a binary relation `P → P → Prop`. -/
instance instFunLike : FunLike (StrongInclusion P) P (P → Prop) where
  coe s := s.rel
  coe_injective s t h := by cases s; cases t; congr

@[simp] lemma rel_eq_coe (s : StrongInclusion P) : s.rel = s := rfl
@[simp, norm_cast] lemma coe_mk (r : P → P → Prop) (hr : IsStrongInclusion r) :
    ((mk r hr : StrongInclusion P) : P → P → Prop) = r := rfl
/-- Coercion of `StrongInclusion P` to binary relations is injective. -/
theorem coe_injective : Function.Injective (fun s : StrongInclusion P ↦ (s : P → P → Prop)) :=
  DFunLike.coe_injective
/-- Two strong inclusions are equal iff they relate the same pairs. -/
theorem ext_rel_iff {s t : StrongInclusion P} : s = t ↔ ∀ x y : P, s x y ↔ t x y :=
  ⟨fun h _ _ ↦ h ▸ Iff.rfl, fun h ↦ coe_injective (funext fun x ↦ funext fun y ↦ propext (h x y))⟩
/-- Partial order on `StrongInclusion P` by relation inclusion. -/
instance instPartialOrder : PartialOrder (StrongInclusion P) :=
  PartialOrder.lift (fun s : StrongInclusion P ↦ (s : P → P → Prop)) coe_injective
/-- Ordering characterization on `StrongInclusion P`. -/
theorem le_def {s t : StrongInclusion P} : s ≤ t ↔ ∀ x y : P, s x y → t x y := Iff.rfl
/-- Any strong inclusion satisfies `s ⊥ ⊥`. -/
theorem bot_bot (s : StrongInclusion P) : s ⊥ ⊥ := s.isStrongInclusion.1.1
/-- Any strong inclusion satisfies `s ⊤ ⊤`. -/
theorem top_top (s : StrongInclusion P) : s ⊤ ⊤ := s.isStrongInclusion.1.2
/-- Antitonicity on the left and monotonicity on the right for a strong inclusion. -/
theorem mono (s : StrongInclusion P) {x a b y : P} (hx : x ≤ a) (hab : s a b) (hy : b ≤ y) :
    s x y := s.isStrongInclusion.2.1 hx hab hy
/-- Closure under binary meets on the right. -/
theorem inf_right (s : StrongInclusion P) {x a b : P} (ha : s x a) (hb : s x b) : s x (a ⊓ b) :=
  s.isStrongInclusion.2.2.1 ha hb
/-- Closure under binary joins on the left. -/
theorem sup_left (s : StrongInclusion P) {x y a : P} (hx : s x a) (hy : s y a) : s (x ⊔ y) a :=
  s.isStrongInclusion.2.2.2.1 hx hy
/-- Closure under pseudocomplementation. -/
theorem compl (s : StrongInclusion P) {a b : P} (hab : s a b) : s bᶜ aᶜ :=
  s.isStrongInclusion.2.2.2.2.1 hab
/-- Every strong inclusion refines `PcdLattice.RatherBelow`. -/
theorem ratherBelow (s : StrongInclusion P) {a b : P} (hab : s a b) : PcdLattice.RatherBelow a b :=
  s.isStrongInclusion.2.2.2.2.2.1 a b hab
/-- Every strong inclusion refines `≤`. -/
theorem le (s : StrongInclusion P) {a b : P} (hab : s a b) : a ≤ b := (s.ratherBelow hab).le
/-- Every strong inclusion is interpolative. -/
theorem interpolates (s : StrongInclusion P) {x y : P} (h : s x y) : ∃ z : P, s x z ∧ s z y :=
  (isInterpolative_iff _).mp s.isStrongInclusion.2.2.2.2.2.2 x y h
@[simp] theorem bot_left (s : StrongInclusion P) (a : P) : s ⊥ a :=
  s.mono le_rfl s.bot_bot bot_le
@[simp] theorem top_right (s : StrongInclusion P) (a : P) : s a ⊤ :=
  s.mono le_top s.top_top le_rfl

end Basic
end StrongInclusion

namespace SubpcdLattice

/-- A strong inclusion `lhd` on a sub-pcd-lattice `P` of a frame `L` is *compatible with `L`* if
`P` is a suplattice base of `L` and every `a : P` is the ambient join of `{b : P | lhd b a}`. -/
def IsCompatible {L : Type*} [Order.Frame L] (P : SubpcdLattice L) (lhd : StrongInclusion P) :
    Prop :=
  FormalTopology.IsSuplatticeBase (P : Set L) ∧
    ∀ a : P, (a : L) = sSup {x : L | ∃ b : P, (b : L) = x ∧ lhd b a}

/-- Definitional equation for `Order.SubpcdLattice.IsCompatible`. -/
theorem isCompatible_def {L : Type*} [Order.Frame L] (P : SubpcdLattice L)
    (lhd : StrongInclusion P) :
    P.IsCompatible lhd =
      (FormalTopology.IsSuplatticeBase (P : Set L) ∧
        ∀ a : P, (a : L) = sSup {x : L | ∃ b : P, (b : L) = x ∧ lhd b a}) :=
  rfl

/-- Logical equivalence unfolding `Order.SubpcdLattice.IsCompatible`. -/
@[simp, grind =]
theorem isCompatible_iff {L : Type*} [Order.Frame L] {P : SubpcdLattice L}
    {lhd : StrongInclusion P} :
    P.IsCompatible lhd ↔
      FormalTopology.IsSuplatticeBase (P : Set L) ∧
        ∀ a : P, (a : L) = sSup {x : L | ∃ b : P, (b : L) = x ∧ lhd b a} :=
  Iff.rfl

/-- If `lhd` is compatible with `L`, then `P` is a suplattice base of `L`. -/
theorem IsCompatible.isSuplatticeBase {L : Type*} [Order.Frame L] {P : SubpcdLattice L}
    {lhd : StrongInclusion P} (h : P.IsCompatible lhd) :
    FormalTopology.IsSuplatticeBase (P : Set L) :=
  h.1

/-- Compatibility join identity `(a : L) = sSup {x : L | ∃ b : P, (b : L) = x ∧ lhd b a}`. -/
theorem IsCompatible.eq_sSup {L : Type*} [Order.Frame L] {P : SubpcdLattice L}
    {lhd : StrongInclusion P} (h : P.IsCompatible lhd) (a : P) :
    (a : L) = sSup {x : L | ∃ b : P, (b : L) = x ∧ lhd b a} :=
  h.2 a

/-- If `P` admits a compatible strong inclusion, then `(P : Set L)` is a strongly regular basis
of `L`. -/
theorem IsCompatible.isStronglyRegularBasis {L : Type*} [Order.Frame L] {P : SubpcdLattice L}
    {lhd : StrongInclusion P} (h : P.IsCompatible lhd) :
    IsStronglyRegularBasis (P : Set L) := by
  rw [isStronglyRegularBasis_iff]
  refine ⟨h.isSuplatticeBase, fun a ↦ le_antisymm ?_ (sSup_le ?_)⟩
  · conv_lhs => rw [h.eq_sSup a]
    refine sSup_le ?_
    rintro _ ⟨b, rfl, hba⟩
    let Pset : Set L := (P : Set L)
    let Y : Pset → Pset → Prop := fun u v ↦ lhd ⟨u.1, u.2⟩ ⟨v.1, v.2⟩
    have hYR : Y ≤ fun u v : Pset ↦ Order.RatherBelow (u : L) (v : L) :=
      fun u v huv ↦ SubpcdLattice.ratherBelow_iff.mp (lhd.ratherBelow huv)
    have hYI : IsInterpolative Y := by
      rw [isInterpolative_iff]
      exact fun u v huv ↦
        let ⟨w, huw, hwv⟩ := lhd.interpolates huv
        ⟨⟨w.1, w.2⟩, huw, hwv⟩
    exact le_sSup ⟨b, rfl, le_strongRatherBelowOn hYR hYI ⟨b.1, b.2⟩ ⟨a.1, a.2⟩ hba⟩
  · rintro _ ⟨b, rfl, hba⟩
    exact hba.le

end SubpcdLattice

namespace PcdLattice

section LargestInterp

variable {P : Type*} [PcdLattice P]

/-- The largest interpolative subrelation of `PcdLattice.RatherBelow` on any pcd-lattice `P`,
bundled as a `StrongInclusion P`. -/
def strongInclusionLargestInterp : StrongInclusion P where
  rel := largestInterpolative (RatherBelow (P := P))
  isStrongInclusion := by
    let R₀ : P → P → Prop := largestInterpolative (RatherBelow (P := P))
    have hR₀_le : R₀ ≤ RatherBelow := largestInterpolative_le _
    have hR₀_interp : IsInterpolative R₀ := isInterpolative_largestInterpolative _
    have hbot_top : R₀ ⊥ ⊥ ∧ R₀ ⊤ ⊤ := by
      let Y : P → P → Prop := fun x y ↦ (x = ⊥ ∧ y = ⊥) ∨ (x = ⊤ ∧ y = ⊤)
      have hYR : Y ≤ RatherBelow := by
        rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [bot_ratherBelow ⊥, ratherBelow_top ⊤]
      have hYI : IsInterpolative Y := by
        rw [isInterpolative_iff]; rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [⟨⊥, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩,
          ⟨⊤, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩]
      have hle := le_largestInterpolative hYR hYI
      exact ⟨hle ⊥ ⊥ (Or.inl ⟨rfl, rfl⟩), hle ⊤ ⊤ (Or.inr ⟨rfl, rfl⟩)⟩
    have hmono : ∀ ⦃x a b y : P⦄, x ≤ a → R₀ a b → b ≤ y → R₀ x y := by
      intro x a b y hx hab hy
      let Y : P → P → Prop := fun u v ↦ ∃ a' b' : P, u ≤ a' ∧ R₀ a' b' ∧ b' ≤ v
      have hYR : Y ≤ RatherBelow := fun _ _ ⟨a', b', hua, hab', hbv⟩ ↦
        (hR₀_le a' b' hab').mono hua hbv
      have hYI : IsInterpolative Y := by
        rw [isInterpolative_iff]; rintro u v ⟨a', b', hua, hab', hbv⟩
        obtain ⟨w, haw, hwb⟩ := (isInterpolative_iff _).mp hR₀_interp a' b' hab'
        exact ⟨w, ⟨a', w, hua, haw, le_rfl⟩, ⟨w, b', le_rfl, hwb, hbv⟩⟩
      exact le_largestInterpolative hYR hYI x y ⟨a, b, hx, hab, hy⟩
    have hinf : ∀ ⦃x a b : P⦄, R₀ x a → R₀ x b → R₀ x (a ⊓ b) := by
      intro x a b hxa hxb
      let Y : P → P → Prop := fun u v ↦ R₀ u v ∨ ∃ a' b' : P, v = a' ⊓ b' ∧ R₀ u a' ∧ R₀ u b'
      have hYR : Y ≤ RatherBelow := fun u v h ↦
        h.elim (hR₀_le u v) fun ⟨a', b', hv, hua, hub⟩ ↦
          hv ▸ (hR₀_le u a' hua).inf_right (hR₀_le u b' hub)
      have hYI : IsInterpolative Y := by
        rw [isInterpolative_iff]; rintro u v (huv | ⟨a', b', rfl, hua, hub⟩)
        · obtain ⟨w, huw, hwv⟩ := (isInterpolative_iff _).mp hR₀_interp u v huv
          exact ⟨w, Or.inl huw, Or.inl hwv⟩
        · obtain ⟨z₁, huz₁, hz₁a⟩ := (isInterpolative_iff _).mp hR₀_interp u a' hua
          obtain ⟨z₂, huz₂, hz₂b⟩ := (isInterpolative_iff _).mp hR₀_interp u b' hub
          exact ⟨z₁ ⊓ z₂, Or.inr ⟨z₁, z₂, rfl, huz₁, huz₂⟩,
            Or.inr ⟨a', b', rfl, hmono inf_le_left hz₁a le_rfl, hmono inf_le_right hz₂b le_rfl⟩⟩
      exact le_largestInterpolative hYR hYI x (a ⊓ b) (Or.inr ⟨a, b, rfl, hxa, hxb⟩)
    have hsup : ∀ ⦃x y a : P⦄, R₀ x a → R₀ y a → R₀ (x ⊔ y) a := by
      intro x y a hxa hya
      let Y : P → P → Prop := fun u v ↦ R₀ u v ∨ ∃ a' b' : P, u = a' ⊔ b' ∧ R₀ a' v ∧ R₀ b' v
      have hYR : Y ≤ RatherBelow := fun u v h ↦
        h.elim (hR₀_le u v) fun ⟨a', b', hu, hav, hbv⟩ ↦
          hu ▸ (hR₀_le a' v hav).sup_left (hR₀_le b' v hbv)
      have hYI : IsInterpolative Y := by
        rw [isInterpolative_iff]; rintro u v (huv | ⟨a', b', rfl, hav, hbv⟩)
        · obtain ⟨w, huw, hwv⟩ := (isInterpolative_iff _).mp hR₀_interp u v huv
          exact ⟨w, Or.inl huw, Or.inl hwv⟩
        · obtain ⟨z₁, ha'z₁, hz₁v⟩ := (isInterpolative_iff _).mp hR₀_interp a' v hav
          obtain ⟨z₂, hb'z₂, hz₂v⟩ := (isInterpolative_iff _).mp hR₀_interp b' v hbv
          exact ⟨z₁ ⊔ z₂,
            Or.inr ⟨a', b', rfl, hmono le_rfl ha'z₁ le_sup_left, hmono le_rfl hb'z₂ le_sup_right⟩,
            Or.inr ⟨z₁, z₂, rfl, hz₁v, hz₂v⟩⟩
      exact le_largestInterpolative hYR hYI (x ⊔ y) a (Or.inr ⟨x, y, rfl, hxa, hya⟩)
    have hcompl : ∀ ⦃a b : P⦄, R₀ a b → R₀ bᶜ aᶜ := by
      intro a b hab
      let Y : P → P → Prop := fun u v ↦ R₀ u v ∨ ∃ a' b' : P, u = b'ᶜ ∧ v = a'ᶜ ∧ R₀ a' b'
      have hYR : Y ≤ RatherBelow := fun u v h ↦
        h.elim (hR₀_le u v) fun ⟨a', b', hu, hv, hab'⟩ ↦
          hu ▸ hv ▸ (hR₀_le a' b' hab').compl
      have hYI : IsInterpolative Y := by
        rw [isInterpolative_iff]; rintro u v (huv | ⟨a', b', rfl, rfl, hab'⟩)
        · obtain ⟨w, huw, hwv⟩ := (isInterpolative_iff _).mp hR₀_interp u v huv
          exact ⟨w, Or.inl huw, Or.inl hwv⟩
        · obtain ⟨c, hac, hcb⟩ := (isInterpolative_iff _).mp hR₀_interp a' b' hab'
          exact ⟨cᶜ, Or.inr ⟨c, b', rfl, rfl, hcb⟩, Or.inr ⟨a', c, rfl, rfl, hac⟩⟩
      exact le_largestInterpolative hYR hYI bᶜ aᶜ (Or.inr ⟨a, b, rfl, rfl, hab⟩)
    exact ⟨hbot_top, hmono, hinf, hsup, hcompl, hR₀_le, hR₀_interp⟩

/-- Definitional equation for `Order.PcdLattice.strongInclusionLargestInterp`. -/
theorem strongInclusionLargestInterp_def :
    (strongInclusionLargestInterp (P := P) : P → P → Prop) =
      largestInterpolative (RatherBelow (P := P)) := rfl
@[simp, grind =] theorem strongInclusionLargestInterp_apply (x y : P) :
    strongInclusionLargestInterp x y ↔ largestInterpolative (RatherBelow (P := P)) x y := Iff.rfl

/-- `Order.PcdLattice.strongInclusionLargestInterp` is the largest strong inclusion on `P`. -/
theorem le_strongInclusionLargestInterp (s : StrongInclusion P) :
    s ≤ strongInclusionLargestInterp :=
  fun x y hxy ↦
    le_largestInterpolative s.isStrongInclusion.2.2.2.2.2.1 s.isStrongInclusion.2.2.2.2.2.2 x y hxy

/-- On a `SubpcdLattice L`, `largestInterpolative PcdLattice.RatherBelow` coincides with
`StrongRatherBelowOn (P : Set L)`. -/
theorem largestInterpolative_ratherBelow_eq_strongRatherBelowOn {L : Type*} [Order.Frame L]
    (P : SubpcdLattice L) :
    largestInterpolative (RatherBelow (P := P)) = StrongRatherBelowOn (P : Set L) := by
  rw [strongRatherBelowOn_def]; congr 1; funext x y; exact propext SubpcdLattice.ratherBelow_iff

end LargestInterp
end PcdLattice

namespace SubpcdLattice

/-- If `P : SubpcdLattice L` forms a strongly regular basis of `L`, then
`PcdLattice.strongInclusionLargestInterp` is compatible with `L`. -/
theorem isCompatible_strongInclusionLargestInterp {L : Type*} [Order.Frame L]
    {P : SubpcdLattice L} (hreg : IsStronglyRegularBasis (P : Set L)) :
    P.IsCompatible (PcdLattice.strongInclusionLargestInterp (P := P)) := by
  rw [isStronglyRegularBasis_iff] at hreg
  refine ⟨hreg.1, fun a ↦ ?_⟩
  conv_lhs => rw [hreg.2 ⟨a, a.2⟩]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, PcdLattice.strongInclusionLargestInterp_apply,
    PcdLattice.largestInterpolative_ratherBelow_eq_strongRatherBelowOn]
  exact ⟨fun ⟨b, hbx, hba⟩ ↦ ⟨⟨b, b.2⟩, hbx, hba⟩, fun ⟨b, hbx, hba⟩ ↦ ⟨⟨b, b.2⟩, hbx, hba⟩⟩

end SubpcdLattice

/-! ### Part 2: Inductive strong inclusions -/

section InductiveStrongInclusion

variable {P : Type*} [PcdLattice P]

/-- The inductively generated strong inclusion `StrongInclusionGen R` on a pcd-lattice `P`,
defined as the least relation containing `R` and closed under `(⊥, ⊥)`, `(⊤, ⊤)`,
monotonicity, right meets, left joins, and pseudocomplementation. -/
inductive StrongInclusionGen (R : P → P → Prop) : P → P → Prop
  | rel {x y : P} : R x y → StrongInclusionGen R x y
  | bot : StrongInclusionGen R ⊥ ⊥
  | top : StrongInclusionGen R ⊤ ⊤
  | mono {x a b y : P} : x ≤ a → StrongInclusionGen R a b → b ≤ y → StrongInclusionGen R x y
  | inf_right {x a b : P} :
      StrongInclusionGen R x a → StrongInclusionGen R x b → StrongInclusionGen R x (a ⊓ b)
  | sup_left {x y a : P} :
      StrongInclusionGen R x a → StrongInclusionGen R y a → StrongInclusionGen R (x ⊔ y) a
  | compl {a b : P} : StrongInclusionGen R a b → StrongInclusionGen R bᶜ aᶜ

/-- Minimality/induction principle for `Order.StrongInclusionGen`: any relation `S` containing `R`
and closed under the five strong-inclusion closure rules contains `StrongInclusionGen R`. -/
theorem strongInclusionGen_le_of_closed {R S : P → P → Prop}
    (hrel : ∀ ⦃x y : P⦄, R x y → S x y)
    (hbot : S ⊥ ⊥) (htop : S ⊤ ⊤)
    (hmono : ∀ ⦃x a b y : P⦄, x ≤ a → S a b → b ≤ y → S x y)
    (hinf : ∀ ⦃x a b : P⦄, S x a → S x b → S x (a ⊓ b))
    (hsup : ∀ ⦃x y a : P⦄, S x a → S y a → S (x ⊔ y) a)
    (hcompl : ∀ ⦃a b : P⦄, S a b → S bᶜ aᶜ) :
    StrongInclusionGen R ≤ S := by
  intro x y h
  induction h with
  | rel hxy => exact hrel hxy
  | bot => exact hbot
  | top => exact htop
  | mono hx _ hy ih => exact hmono hx ih hy
  | inf_right _ _ iha ihb => exact hinf iha ihb
  | sup_left _ _ ihx ihy => exact hsup ihx ihy
  | compl _ ih => exact hcompl ih

/-- Any strong inclusion `s : StrongInclusion P` containing `R` contains `StrongInclusionGen R`. -/
theorem strongInclusionGen_le_strongInclusion {R : P → P → Prop} (s : StrongInclusion P)
    (hR : ∀ x y : P, R x y → s x y) : StrongInclusionGen R ≤ s :=
  strongInclusionGen_le_of_closed (fun _ _ h ↦ hR _ _ h) s.bot_bot s.top_top
    (fun _ _ _ _ hx hab hy ↦ s.mono hx hab hy) (fun _ _ _ ha hb ↦ s.inf_right ha hb)
    (fun _ _ _ hx hy ↦ s.sup_left hx hy) (fun _ _ hab ↦ s.compl hab)

/-- If `R ≤ PcdLattice.RatherBelow`, then `StrongInclusionGen R ≤ PcdLattice.RatherBelow`. -/
theorem strongInclusionGen_le_ratherBelow {R : P → P → Prop}
    (hR : ∀ x y : P, R x y → PcdLattice.RatherBelow x y) :
    StrongInclusionGen R ≤ PcdLattice.RatherBelow :=
  strongInclusionGen_le_of_closed (fun _ _ h ↦ hR _ _ h)
    (PcdLattice.bot_ratherBelow ⊥) (PcdLattice.ratherBelow_top ⊤)
    (fun _ _ _ _ hx hab hy ↦ hab.mono hx hy) (fun _ _ _ ha hb ↦ ha.inf_right hb)
    (fun _ _ _ hx hy ↦ hx.sup_left hy) (fun _ _ hab ↦ hab.compl)

/-- If `R` is interpolative, then `StrongInclusionGen R` is interpolative. -/
theorem isInterpolative_strongInclusionGen {R : P → P → Prop} (hinterp : IsInterpolative R) :
    IsInterpolative (StrongInclusionGen R) := by
  rw [isInterpolative_iff] at hinterp ⊢
  intro x y h
  induction h with
  | rel hxy => obtain ⟨z, hxz, hzy⟩ := hinterp _ _ hxy; exact ⟨z, .rel hxz, .rel hzy⟩
  | bot => exact ⟨⊥, .bot, .bot⟩
  | top => exact ⟨⊤, .top, .top⟩
  | mono hx _ hy ih =>
    obtain ⟨z, haz, hzb⟩ := ih; exact ⟨z, .mono hx haz le_rfl, .mono le_rfl hzb hy⟩
  | inf_right _ _ iha ihb =>
    obtain ⟨c₁, hxc₁, hc₁a⟩ := iha; obtain ⟨c₂, hxc₂, hc₂b⟩ := ihb
    exact ⟨c₁ ⊓ c₂, .inf_right hxc₁ hxc₂,
      .inf_right (.mono inf_le_left hc₁a le_rfl) (.mono inf_le_right hc₂b le_rfl)⟩
  | sup_left _ _ ihx ihy =>
    obtain ⟨c₁, hxc₁, hc₁a⟩ := ihx; obtain ⟨c₂, hyc₂, hc₂a⟩ := ihy
    exact ⟨c₁ ⊔ c₂,
      .sup_left (.mono le_rfl hxc₁ le_sup_left) (.mono le_rfl hyc₂ le_sup_right),
      .sup_left hc₁a hc₂a⟩
  | compl _ ih => obtain ⟨z, haz, hzb⟩ := ih; exact ⟨zᶜ, .compl hzb, .compl haz⟩

/-- The strong inclusion inductively generated by an interpolative subrelation `R` of
`PcdLattice.RatherBelow`. -/
def StrongInclusion.inductive (R : P → P → Prop) (hinterp : IsInterpolative R)
    (hR : ∀ x y : P, R x y → PcdLattice.RatherBelow x y) : StrongInclusion P where
  rel := StrongInclusionGen R
  isStrongInclusion :=
    ⟨⟨.bot, .top⟩, fun _ _ _ _ hx hab hy ↦ .mono hx hab hy,
      fun _ _ _ ha hb ↦ .inf_right ha hb, fun _ _ _ hx hy ↦ .sup_left hx hy,
      fun _ _ hab ↦ .compl hab, strongInclusionGen_le_ratherBelow hR,
      isInterpolative_strongInclusionGen hinterp⟩

/-- Definitional characterization of `StrongInclusion.inductive`. -/
theorem StrongInclusion.inductive_def (R : P → P → Prop) (hinterp : IsInterpolative R)
    (hR : ∀ x y : P, R x y → PcdLattice.RatherBelow x y) :
    (StrongInclusion.inductive R hinterp hR : P → P → Prop) = StrongInclusionGen R := rfl
@[simp, grind =] theorem StrongInclusion.inductive_apply (R : P → P → Prop)
    (hinterp : IsInterpolative R) (hR : ∀ x y : P, R x y → PcdLattice.RatherBelow x y)
    (x y : P) : StrongInclusion.inductive R hinterp hR x y ↔ StrongInclusionGen R x y := Iff.rfl
/-- Minimality of `StrongInclusion.inductive` among strong inclusions containing `R`. -/
theorem StrongInclusion.inductive_le {R : P → P → Prop} (hinterp : IsInterpolative R)
    (hR : ∀ x y : P, R x y → PcdLattice.RatherBelow x y) {s : StrongInclusion P}
    (hs : ∀ x y : P, R x y → s x y) : StrongInclusion.inductive R hinterp hR ≤ s :=
  strongInclusionGen_le_strongInclusion s hs

/-- The empty relation generates the discrete least strong inclusion `x = ⊥ ∨ y = ⊤`. -/
theorem strongInclusionGen_bot_iff {x y : P} :
    StrongInclusionGen (fun _ _ : P ↦ False) x y ↔ x = ⊥ ∨ y = ⊤ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · refine strongInclusionGen_le_of_closed (R := fun _ _ : P ↦ False)
      (S := fun u v : P ↦ u = ⊥ ∨ v = ⊤) (fun _ _ h' ↦ False.elim h')
      (Or.inl rfl) (Or.inr rfl) ?_ ?_ ?_ ?_ x y h
    · rintro _ _ _ _ hx (rfl | rfl) hy
      · exact Or.inl (le_bot_iff.mp hx)
      · exact Or.inr (top_le_iff.mp hy)
    · rintro _ _ _ (hx | ha) (hx' | hb)
      exacts [Or.inl hx, Or.inl hx, Or.inl hx', Or.inr (by simp [ha, hb])]
    · rintro _ _ _ (hx | ha) (hy | ha')
      exacts [Or.inl (by simp [hx, hy]), Or.inr ha', Or.inr ha, Or.inr ha]
    · rintro _ _ (rfl | rfl)
      exacts [Or.inr PcdLattice.compl_bot', Or.inl PcdLattice.compl_top']
  · rintro (rfl | rfl)
    exacts [.mono le_rfl .bot bot_le, .mono le_top .top le_rfl]

/-- The least strong inclusion `⊥` on a pcd-lattice `P`, given by `StrongInclusion.inductive ⊥`. -/
instance StrongInclusion.instOrderBot : OrderBot (StrongInclusion P) where
  bot := StrongInclusion.inductive (fun _ _ : P ↦ False)
    (by rw [isInterpolative_iff]; intro _ _ h; exact False.elim h) (fun _ _ h ↦ False.elim h)
  bot_le s x y h := by
    have hgen : StrongInclusionGen (fun _ _ : P ↦ False) x y := h
    rw [strongInclusionGen_bot_iff] at hgen
    rcases hgen with rfl | rfl
    exacts [s.bot_left y, s.top_right x]

@[simp, grind =] theorem StrongInclusion.bot_apply {x y : P} :
    (⊥ : StrongInclusion P) x y ↔ x = ⊥ ∨ y = ⊤ := strongInclusionGen_bot_iff

end InductiveStrongInclusion

/-! ### Part 3: Round ideals and compact regular representation -/

/-- A *round ideal* of a pcd-lattice `P` equipped with a strong inclusion `lhd` is an order ideal
`toIdeal : Order.Ideal P` such that every `b ∈ toIdeal` admits `a ∈ toIdeal` with `lhd b a`. -/
@[ext]
structure RoundIdeal (P : Type*) [PcdLattice P] (lhd : StrongInclusion P) extends
    Order.Ideal P where
  /-- Roundness property: every element of the ideal is strongly below another element of it. -/
  round' : ∀ b ∈ toIdeal, ∃ a ∈ toIdeal, lhd b a

namespace RoundIdeal

section LatticeAndFrame

variable {P : Type*} [PcdLattice P] {lhd : StrongInclusion P}

/-- Coercion from `RoundIdeal P lhd` to `Order.Ideal P` is injective. -/
theorem toIdeal_injective : Function.Injective (toIdeal : RoundIdeal P lhd → Order.Ideal P) := by
  intro I J h
  cases I
  cases J
  congr

/-- `SetLike` instance on `RoundIdeal P lhd`. -/
instance instSetLike : SetLike (RoundIdeal P lhd) P where
  coe I := I.toIdeal
  coe_injective _ _ h := toIdeal_injective (SetLike.coe_injective h)

/-- Partial order on `RoundIdeal P lhd` by subset inclusion. -/
instance instPartialOrder : PartialOrder (RoundIdeal P lhd) := .ofSetLike (RoundIdeal P lhd)

@[simp] lemma mem_toIdeal {I : RoundIdeal P lhd} {x : P} : x ∈ I.toIdeal ↔ x ∈ I := Iff.rfl
@[simp] lemma coe_toIdeal (I : RoundIdeal P lhd) : (I.toIdeal : Set P) = I := rfl
/-- Two round ideals are equal if and only if they have the same elements. -/
theorem ext_mem_iff {I J : RoundIdeal P lhd} : I = J ↔ ∀ x : P, x ∈ I ↔ x ∈ J := SetLike.ext_iff
/-- Subset inclusion on carriers coincides with `≤` on `RoundIdeal P lhd`. -/
theorem coe_subset_coe {I J : RoundIdeal P lhd} : (I : Set P) ⊆ J ↔ I ≤ J := Iff.rfl
/-- Inclusion of underlying `Order.Ideal`s coincides with `≤` on `RoundIdeal P lhd`. -/
theorem toIdeal_le_toIdeal {I J : RoundIdeal P lhd} : I.toIdeal ≤ J.toIdeal ↔ I ≤ J := Iff.rfl
/-- Roundness: every element `b ∈ I` is strongly below some `a ∈ I`. -/
theorem round (I : RoundIdeal P lhd) {b : P} (hb : b ∈ I) : ∃ a ∈ I, lhd b a := I.round' b hb
/-- Round ideals are downward closed. -/
theorem lower (I : RoundIdeal P lhd) {x y : P} (hxy : x ≤ y) (hy : y ∈ I) : x ∈ I :=
  I.toIdeal.lower hxy hy
@[simp] theorem bot_mem (I : RoundIdeal P lhd) : ⊥ ∈ I := I.toIdeal.bot_mem
/-- Binary joins in `P` preserve membership in a round ideal. -/
theorem sup_mem (I : RoundIdeal P lhd) {x y : P} (hx : x ∈ I) (hy : y ∈ I) : x ⊔ y ∈ I :=
  Order.Ideal.sup_mem hx hy
@[simp] theorem sup_mem_iff (I : RoundIdeal P lhd) {x y : P} : x ⊔ y ∈ I ↔ x ∈ I ∧ y ∈ I :=
  Order.Ideal.sup_mem_iff
@[simp] theorem finsetSup_mem_iff (I : RoundIdeal P lhd) {ι : Type*} {f : ι → P}
    {s : Finset ι} : s.sup f ∈ I ↔ ∀ i ∈ s, f i ∈ I :=
  Order.Ideal.finsetSup_mem_iff I.toIdeal

/-- Top round ideal consisting of all elements of `P`. -/
instance instTop : Top (RoundIdeal P lhd) where
  top := ⟨⊤, fun b _ ↦ ⟨⊤, trivial, lhd.top_right b⟩⟩

/-- Bottom round ideal `{⊥}`. -/
instance instBot : Bot (RoundIdeal P lhd) where
  bot := ⟨⊥, fun _ hb ↦ ⟨⊥, Order.Ideal.bot_mem _,
    lhd.mono (Order.Ideal.mem_principal.mp hb) lhd.bot_bot le_rfl⟩⟩

/-- Intersection of two round ideals is round. -/
instance instInf : Min (RoundIdeal P lhd) where
  min I J :=
    { toIdeal := I.toIdeal ⊓ J.toIdeal
      round' := fun _ ⟨hbI, hbJ⟩ ↦
        let ⟨a₁, ha₁, h₁⟩ := I.round hbI
        let ⟨a₂, ha₂, h₂⟩ := J.round hbJ
        ⟨a₁ ⊓ a₂, ⟨I.lower inf_le_left ha₁, J.lower inf_le_right ha₂⟩, lhd.inf_right h₁ h₂⟩ }

/-- Binary join of two round ideals in `Order.Ideal P` is round. -/
instance instSup : Max (RoundIdeal P lhd) where
  max I J :=
    { toIdeal := I.toIdeal ⊔ J.toIdeal
      round' := fun _ hb ↦ by
        obtain ⟨i, hi, j, hj, hle⟩ := Order.Ideal.mem_sup.mp hb
        obtain ⟨i', hi', hii'⟩ := I.round hi
        obtain ⟨j', hj', hjj'⟩ := J.round hj
        exact ⟨i' ⊔ j', Order.Ideal.mem_sup.mpr ⟨i', hi', j', hj', le_rfl⟩, lhd.mono hle
          (lhd.sup_left (lhd.mono le_rfl hii' le_sup_left) (lhd.mono le_rfl hjj' le_sup_right))
          le_rfl⟩ }

/-- Arbitrary join `sSup 𝒮` of round ideals, computed as the finitary ideal span in
`Order.Ideal P`. -/
instance instSupSet : SupSet (RoundIdeal P lhd) where
  sSup 𝒮 :=
    { carrier := {x : P | ∃ u : Finset P, (∀ y ∈ u, ∃ I ∈ 𝒮, y ∈ I) ∧ x ≤ u.sup id}
      lower' := fun _ _ hyx ⟨u, hu, hxs⟩ ↦ ⟨u, hu, hyx.trans hxs⟩
      nonempty' := ⟨⊥, ∅, by simp, by simp⟩
      directed' := by
        classical
        rintro x ⟨u₁, hu₁, hx⟩ y ⟨u₂, hu₂, hy⟩
        exact ⟨x ⊔ y, ⟨u₁ ∪ u₂, fun a ha ↦ (Finset.mem_union.mp ha).elim (hu₁ a) (hu₂ a),
          by rw [Finset.sup_union]; exact sup_le_sup hx hy⟩, le_sup_left, le_sup_right⟩
      round' := fun _ ⟨u, hu, hxu⟩ ↦ by
        have hstep : ∀ t : Finset P, (∀ y ∈ t, ∃ I ∈ 𝒮, y ∈ I) →
            ∃ v : Finset P, (∀ z ∈ v, ∃ I ∈ 𝒮, z ∈ I) ∧ lhd (t.sup id) (v.sup id) := by
          classical
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; exact ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩
          | insert y s _ ih =>
            intro hs
            obtain ⟨v, hv, hsv⟩ := ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz)
            obtain ⟨I, hI, hyI⟩ := hs y (Finset.mem_insert_self y s)
            obtain ⟨a, haI, hya⟩ := I.round hyI
            refine ⟨insert a v, fun z hz ↦ (Finset.mem_insert.mp hz).elim
              (fun h ↦ h ▸ ⟨I, hI, haI⟩) (hv z), ?_⟩
            rw [Finset.sup_insert, Finset.sup_insert, id_eq]
            exact lhd.sup_left (lhd.mono le_rfl hya le_sup_left)
              (lhd.mono le_rfl hsv le_sup_right)
        obtain ⟨v, hv, huv⟩ := hstep u hu
        exact ⟨v.sup id, ⟨v, hv, le_rfl⟩, lhd.mono hxu huv le_rfl⟩ }

@[simp] theorem mem_sSup_iff {𝒮 : Set (RoundIdeal P lhd)} {x : P} :
    x ∈ sSup 𝒮 ↔ ∃ u : Finset P, (∀ y ∈ u, ∃ I ∈ 𝒮, y ∈ I) ∧ x ≤ u.sup id := Iff.rfl
@[simp] theorem mem_inf_iff {I J : RoundIdeal P lhd} {x : P} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl
@[simp] theorem mem_top (x : P) : x ∈ (⊤ : RoundIdeal P lhd) := trivial
@[simp] theorem mem_bot {x : P} : x ∈ (⊥ : RoundIdeal P lhd) ↔ x = ⊥ := by
  change x ∈ (⊥ : Order.Ideal P) ↔ x = ⊥
  rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff]
@[simp] theorem mem_sup_iff {I J : RoundIdeal P lhd} {x : P} :
    x ∈ I ⊔ J ↔ ∃ i ∈ I, ∃ j ∈ J, x ≤ i ⊔ j := Iff.rfl

/-- Complete lattice structure on `RoundIdeal P lhd`. -/
instance instCompleteLattice : CompleteLattice (RoundIdeal P lhd) where
  sup := (· ⊔ ·)
  le_sup_left I J := (le_sup_left : I.toIdeal ≤ I.toIdeal ⊔ J.toIdeal)
  le_sup_right I J := (le_sup_right : J.toIdeal ≤ I.toIdeal ⊔ J.toIdeal)
  sup_le I J K hIK hJK := (sup_le hIK hJK : I.toIdeal ⊔ J.toIdeal ≤ K.toIdeal)
  inf := (· ⊓ ·)
  inf_le_left I J := (inf_le_left : I.toIdeal ⊓ J.toIdeal ≤ I.toIdeal)
  inf_le_right I J := (inf_le_right : I.toIdeal ⊓ J.toIdeal ≤ J.toIdeal)
  le_inf I J K hIJ hIK := (le_inf hIJ hIK : I.toIdeal ≤ J.toIdeal ⊓ K.toIdeal)
  top := ⊤; le_top I := (le_top : I.toIdeal ≤ ⊤)
  bot := ⊥; bot_le I := (bot_le : ⊥ ≤ I.toIdeal)
  __ := completeLatticeOfSup (RoundIdeal P lhd) fun 𝒮 ↦
    ⟨fun I hI x hx ↦ mem_sSup_iff.mpr ⟨{x}, fun y hy ↦ ⟨I, hI, Finset.mem_singleton.mp hy ▸ hx⟩,
        by simp⟩,
      fun J hJ x hx ↦ by
        obtain ⟨u, hu, hxu⟩ := mem_sSup_iff.mp hx
        exact J.lower hxu ((J.finsetSup_mem_iff).mpr fun a ha ↦
          let ⟨I, hI, haI⟩ := hu a ha; hJ hI haI)⟩

/-- The round ideals of `(P, lhd)` form a frame (`\mathcal{R}(P, \lhd)`). -/
instance instFrame : Order.Frame (RoundIdeal P lhd) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun J 𝒮 x hx ↦ by
        rcases mem_inf_iff.mp hx with ⟨hxJ, hxS⟩
        obtain ⟨u, hu, hxu⟩ := mem_sSup_iff.mp hxS
        have hdist : x ≤ u.sup (fun a ↦ x ⊓ a) :=
          (le_inf le_rfl hxu).trans_eq (u.sup_inf_distrib_left id x)
        refine (⨆ I ∈ 𝒮, J ⊓ I).lower hdist ?_
        rw [finsetSup_mem_iff]
        intro a ha
        obtain ⟨I, hI, haI⟩ := hu a ha
        have hJI : x ⊓ a ∈ J ⊓ I := ⟨J.lower inf_le_left hxJ, I.lower inf_le_right haI⟩
        exact le_biSup (fun K ↦ J ⊓ K) hI hJI }

/-- Inhabited instance on `RoundIdeal P lhd` via `⊥`. -/
instance instInhabited : Inhabited (RoundIdeal P lhd) := ⟨⊥⟩

/-- The principal round ideal `\Downarrow a = {b : P | lhd b a}` generated by `a : P`. -/
def principal (lhd : StrongInclusion P) (a : P) : RoundIdeal P lhd where
  carrier := {b : P | lhd b a}
  lower' _ _ hxy hya := lhd.mono hxy hya le_rfl
  nonempty' := ⟨⊥, lhd.bot_left a⟩
  directed' _ hx _ hy := ⟨_, lhd.sup_left hx hy, le_sup_left, le_sup_right⟩
  round' _ hb :=
    let ⟨c, hbc, hca⟩ := lhd.interpolates hb
    ⟨c, hca, hbc⟩

@[simp, grind =]
theorem mem_principal_iff {a b : P} : b ∈ principal lhd a ↔ lhd b a := Iff.rfl

/-- `RoundIdeal.principal lhd` is monotone. -/
theorem principal_mono {a b : P} (hab : a ≤ b) : principal lhd a ≤ principal lhd b :=
  fun _ hx ↦ lhd.mono le_rfl hx hab

/-- The family of principal round ideals forms a suplattice base of `RoundIdeal P lhd`. -/
theorem isSuplatticeBase_range_principal :
    FormalTopology.IsSuplatticeBase (Set.range (principal lhd)) := by
  rw [FormalTopology.isSuplatticeBase_def]
  intro I
  refine le_antisymm (sSup_le fun _ hJ ↦ hJ.2) fun b hbI ↦ ?_
  obtain ⟨a, haI, hba⟩ := I.round hbI
  have hpa_le : principal lhd a ≤ I := fun c hca ↦ I.lower (lhd.le hca) haI
  exact le_sSup (s := {J ∈ Set.range (principal lhd) | J ≤ I}) ⟨⟨a, rfl⟩, hpa_le⟩ hba

/-- The top element `⊤` of `RoundIdeal P lhd` is compact. -/
theorem isCompactElement_top : IsCompactElement (⊤ : RoundIdeal P lhd) := by
  rw [_root_.isCompactElement_iff_exists_le_sSup_of_le_sSup]
  intro 𝒮 htop
  have hmem : (⊤ : P) ∈ sSup 𝒮 := htop (mem_top ⊤)
  obtain ⟨u, hu, htu⟩ := mem_sSup_iff.mp hmem
  classical
  have hex : ∀ t : Finset P, (∀ y ∈ t, ∃ I ∈ 𝒮, y ∈ I) →
      ∃ F : Finset (RoundIdeal P lhd), (F : Set (RoundIdeal P lhd)) ⊆ 𝒮 ∧ t.sup id ∈ F.sup id := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨∅, by simp, ?_⟩
      simp
    | insert y s _ ih =>
      intro hs
      obtain ⟨F, hFsub, hmemF⟩ := ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz)
      obtain ⟨I, hI, hyI⟩ := hs y (Finset.mem_insert_self y s)
      refine ⟨insert I F, ?_, ?_⟩
      · intro K hK
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hK) with rfl | hKF
        · exact hI
        · exact hFsub hKF
      · rw [Finset.sup_insert, Finset.sup_insert, id_eq]
        exact (I ⊔ F.sup id).sup_mem ((le_sup_left : I ≤ I ⊔ F.sup id) hyI)
          ((le_sup_right : F.sup id ≤ I ⊔ F.sup id) hmemF)
  obtain ⟨F, hFsub, hmemF⟩ := hex u hu
  refine ⟨F, hFsub, fun x _ ↦ (F.sup id).lower (le_top.trans htu) hmemF⟩

/-- If `lhd x a`, then `principal lhd x` is rather below `principal lhd a` in `RoundIdeal P lhd`. -/
theorem ratherBelow_principal_of_rel {x a : P} (hxa : lhd x a) :
    Order.RatherBelow (principal lhd x) (principal lhd a) := by
  rw [Order.ratherBelow_iff]
  have hdisj : principal lhd xᶜ ⊓ principal lhd x = ⊥ := by
    refine le_antisymm (fun y ⟨hyc, hy⟩ ↦ ?_) bot_le
    rw [mem_bot, ← le_bot_iff]
    have h1 : y ≤ xᶜ := lhd.le hyc
    have h2 : y ≤ x := lhd.le hy
    calc y ≤ y ⊓ y := le_inf le_rfl le_rfl
      _ ≤ x ⊓ xᶜ := inf_le_inf h2 h1
      _ = ⊥ := PcdLattice.inf_compl_eq_bot' x
  have hle_compl : principal lhd xᶜ ≤ (principal lhd x)ᶜ :=
    le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (inf_comm (principal lhd xᶜ) _ ▸ hdisj))
  obtain ⟨c, hxc, hca⟩ := lhd.interpolates hxa
  obtain ⟨b, hcb, hba⟩ := lhd.interpolates hca
  have htop_mem : (⊤ : P) ∈ principal lhd xᶜ ⊔ principal lhd a := by
    refine mem_sup_iff.mpr ⟨cᶜ, lhd.compl hxc, b, hba, ?_⟩
    exact (PcdLattice.ratherBelow_iff.mp (lhd.ratherBelow hcb)).ge
  have htop_eq : principal lhd xᶜ ⊔ principal lhd a = ⊤ :=
    top_unique fun z _ ↦ (principal lhd xᶜ ⊔ principal lhd a).lower le_top htop_mem
  exact top_unique (htop_eq.symm.le.trans (sup_le_sup_right hle_compl (principal lhd a)))

/-- The frame of round ideals `RoundIdeal P lhd` is regular. -/
instance isRegularFrame : Order.IsRegularFrame (RoundIdeal P lhd) := by
  rw [isRegularFrame_iff_basis isSuplatticeBase_range_principal]
  rintro _ ⟨a, rfl⟩
  refine le_antisymm ?_ (sSup_le fun _ h ↦ h.2.le)
  intro x hx
  obtain ⟨b, hxb, hba⟩ := lhd.interpolates (mem_principal_iff.mp hx)
  exact le_sSup (s := {J ∈ Set.range (principal lhd) | Order.RatherBelow J (principal lhd a)})
    ⟨⟨b, rfl⟩, ratherBelow_principal_of_rel hba⟩ hxb

end LatticeAndFrame

section Representation

variable {L : Type*} [Order.Frame L]

/-- The canonical projection frame homomorphism `RoundIdeal P lhd → L`, sending each round ideal
`I` to its ambient join `sSup {y : L | ∃ b ∈ I, (b : L) = y}`. -/
def projFrameHom (P : SubpcdLattice L) (lhd : StrongInclusion P) :
    FrameHom (RoundIdeal P lhd) L where
  toFun I := sSup {y : L | ∃ b ∈ I, (b : L) = y}
  map_inf' I J := by
    refine le_antisymm (le_inf (sSup_le fun _ ⟨b, hb, hby⟩ ↦ hby ▸ le_sSup ⟨b, hb.1, rfl⟩)
      (sSup_le fun _ ⟨b, hb, hby⟩ ↦ hby ▸ le_sSup ⟨b, hb.2, rfl⟩)) ?_
    rw [sSup_inf_sSup]
    refine iSup₂_le fun p ⟨⟨a, haI, hax⟩, ⟨b, hbJ, hby⟩⟩ ↦ ?_
    rw [← hax, ← hby]
    exact le_sSup ⟨a ⊓ b, ⟨I.lower inf_le_left haI, J.lower inf_le_right hbJ⟩,
      (SubpcdLattice.val_inf a b).symm⟩
  map_top' := top_unique <| le_sSup ⟨⊤, mem_top ⊤, SubpcdLattice.val_top P⟩
  map_sSup' 𝒮 := by
    refine le_antisymm ?_ (sSup_le ?_)
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨u, hu, hxu⟩ := mem_sSup_iff.mp hx
      have hval_sup : ∀ t : Finset P, ((t.sup id : P) : L) = t.sup (fun b ↦ (b : L)) := by
        classical
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert b s _ ih =>
          rw [Finset.sup_insert, Finset.sup_insert, id_eq, SubpcdLattice.val_sup, ih]
      calc (x : L) ≤ ((u.sup id : P) : L) := Subtype.coe_le_coe.mpr hxu
        _ = u.sup (fun b ↦ (b : L)) := hval_sup u
        _ ≤ sSup ((fun I : RoundIdeal P lhd ↦ sSup {y : L | ∃ b ∈ I, (b : L) = y}) '' 𝒮) := by
          refine Finset.sup_le fun b hb ↦ ?_
          obtain ⟨I, hI, hbI⟩ := hu b hb
          exact (le_sSup (s := {y : L | ∃ b ∈ I, (b : L) = y}) ⟨b, hbI, rfl⟩).trans
            (le_sSup (Set.mem_image_of_mem _ hI))
    · rintro _ ⟨I, hI, rfl⟩
      exact sSup_le fun y ⟨b, hb, hby⟩ ↦ le_sSup ⟨b, (le_sSup hI) hb, hby⟩

/-- Definitional equation for `Order.RoundIdeal.projFrameHom`. -/
theorem projFrameHom_def (P : SubpcdLattice L) (lhd : StrongInclusion P) :
    ⇑(projFrameHom P lhd) = fun I : RoundIdeal P lhd ↦ sSup {y : L | ∃ b ∈ I, (b : L) = y} :=
  rfl

/-- Pointwise evaluation formula for `Order.RoundIdeal.projFrameHom`. -/
@[simp, grind =]
theorem projFrameHom_apply (P : SubpcdLattice L) (lhd : StrongInclusion P)
    (I : RoundIdeal P lhd) :
    projFrameHom P lhd I = sSup {y : L | ∃ b ∈ I, (b : L) = y} :=
  rfl

/-- `Order.RoundIdeal.projFrameHom` is always dense. -/
theorem projFrameHom_isDense (P : SubpcdLattice L) (lhd : StrongInclusion P) :
    FrameHom.IsDense (projFrameHom P lhd) := by
  rw [FrameHom.isDense_iff]
  intro I hI
  rw [projFrameHom_apply] at hI
  refine SetLike.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ mem_bot.mp hx ▸ I.bot_mem⟩
  rw [mem_bot]
  have hle : (x : L) ≤ ⊥ := hI ▸ le_sSup ⟨x, hx, rfl⟩
  exact Subtype.coe_injective (le_bot_iff.mp hle)

/-- When `lhd` is compatible with `L`, `projFrameHom` sends `principal lhd a` to `(a : L)`. -/
theorem projFrameHom_principal_eq_of_isCompatible {P : SubpcdLattice L} {lhd : StrongInclusion P}
    (hcompat : P.IsCompatible lhd) (a : P) :
    projFrameHom P lhd (principal lhd a) = (a : L) := by
  rw [projFrameHom_apply]
  calc sSup {y : L | ∃ b ∈ principal lhd a, (b : L) = y}
    _ = sSup {y : L | ∃ b : P, (b : L) = y ∧ lhd b a} := by
      congr 1; ext y; simp only [Set.mem_ofPred_eq, mem_principal_iff, and_comm]
    _ = (a : L) := (hcompat.eq_sSup a).symm

/-- Compactness membership lemma (line 588): in a compact frame `L`, an element `x : P` of a
sub-pcd-lattice `P` belongs to a round ideal `I : RoundIdeal P lhd` if and only if
`(x : L)ᶜ ⊔ sSup {y : L | ∃ b ∈ I, (b : L) = y} = ⊤`. -/
theorem mem_iff_compl_sup_sSup_eq_top (htop : IsCompactElement (⊤ : L))
    {P : SubpcdLattice L} {lhd : StrongInclusion P} (I : RoundIdeal P lhd) (x : P) :
    x ∈ I ↔ (x : L)ᶜ ⊔ sSup {y : L | ∃ b ∈ I, (b : L) = y} = ⊤ := by
  refine ⟨fun hx ↦ ?_, fun htop_eq ↦ ?_⟩
  · obtain ⟨a, haI, hxa⟩ := I.round hx
    have hrb : Order.RatherBelow (x : L) (a : L) :=
      SubpcdLattice.ratherBelow_iff.mp (lhd.ratherBelow hxa)
    rw [Order.ratherBelow_iff] at hrb
    have ha_le : (a : L) ≤ sSup {y : L | ∃ b ∈ I, (b : L) = y} := le_sSup ⟨a, haI, rfl⟩
    exact top_unique (hrb.symm.le.trans (sup_le_sup_left ha_le (x : L)ᶜ))
  · have hle : (⊤ : L) ≤ sSup (insert (x : L)ᶜ {y : L | ∃ b ∈ I, (b : L) = y}) := by
      calc (⊤ : L) = (x : L)ᶜ ⊔ sSup {y : L | ∃ b ∈ I, (b : L) = y} := htop_eq.symm
        _ ≤ sSup (insert (x : L)ᶜ {y : L | ∃ b ∈ I, (b : L) = y}) :=
          sup_le (le_sSup (Set.mem_insert _ _))
            (sSup_le fun y hy ↦ le_sSup (Set.mem_insert_of_mem _ hy))
    obtain ⟨F, hFsub, hFtop⟩ :=
      (_root_.isCompactElement_iff_exists_le_sSup_of_le_sSup (⊤ : L)).mp htop _ hle
    classical
    let G : Finset L := F.erase (x : L)ᶜ
    have hGsub : ∀ y ∈ G, ∃ b ∈ I, (b : L) = y := fun y hy ↦
      (hFsub (Finset.mem_of_mem_erase hy)).resolve_left (Finset.ne_of_mem_erase hy)
    have hex : ∀ t : Finset L, (∀ y ∈ t, ∃ b ∈ I, (b : L) = y) →
        ∃ u : Finset P, (∀ b ∈ u, b ∈ I) ∧ t.sup id = ((u.sup id : P) : L) := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; exact ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩
      | insert y s _ ih =>
        intro hs
        obtain ⟨u, hu, hsu⟩ := ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz)
        obtain ⟨b, hbI, rfl⟩ := hs y (Finset.mem_insert_self y s)
        refine ⟨insert b u, fun z hz ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hz with rfl | hzu
          · exact hbI
          · exact hu z hzu
        · simp only [Finset.sup_insert, id_eq, SubpcdLattice.val_sup, hsu]
    obtain ⟨u, huI, hGu⟩ := hex G hGsub
    let a : P := u.sup id
    have haI : a ∈ I := (I.finsetSup_mem_iff).mpr huI
    have htopG : (⊤ : L) ≤ (x : L)ᶜ ⊔ (a : L) := by
      rw [← hGu]
      refine hFtop.trans (Finset.sup_le fun y hy ↦ ?_)
      by_cases hyx : y = (x : L)ᶜ
      · subst hyx; exact le_sup_left
      · exact (Finset.le_sup (Finset.mem_erase.mpr ⟨hyx, hy⟩)).trans le_sup_right
    have hxa : (x : L) ≤ (a : L) := by
      calc (x : L) = (x : L) ⊓ ⊤ := (inf_top_eq _).symm
        _ ≤ (x : L) ⊓ ((x : L)ᶜ ⊔ (a : L)) := inf_le_inf_left _ htopG
        _ = ((x : L) ⊓ (x : L)ᶜ) ⊔ ((x : L) ⊓ (a : L)) := inf_sup_left _ _ _
        _ = (x : L) ⊓ (a : L) := by rw [inf_compl_eq_bot, bot_sup_eq]
        _ ≤ (a : L) := inf_le_right
    exact I.lower hxa haI

/-- Compatibility join lemma for `projFrameHom` on
`⨆ (a : P) (_ : (a : L) ≤ z), principal lhd a`. -/
theorem projFrameHom_biSup_le_eq {P : SubpcdLattice L} {lhd : StrongInclusion P}
    (hcompat : P.IsCompatible lhd) (z : L) :
    projFrameHom P lhd (⨆ (a : P) (_ : (a : L) ≤ z), principal lhd a) = z := by
  simp_rw [map_iSup, projFrameHom_principal_eq_of_isCompatible hcompat]
  have hbase := hcompat.isSuplatticeBase
  rw [FormalTopology.isSuplatticeBase_def] at hbase
  refine le_antisymm (iSup₂_le fun a ha ↦ ha) ?_
  nth_rw 1 [← hbase z]
  exact sSup_le fun x ⟨hxP, hxz⟩ ↦
    le_iSup₂ (f := fun (a : P) (_ : (a : L) ≤ z) ↦ (a : L)) ⟨x, hxP⟩ hxz

/-- Order isomorphism `RoundIdeal P lhd ≃o L` for any compact frame `L` and compatible strong
inclusion `lhd` on `P : SubpcdLattice L`. -/
noncomputable def orderIsoOfIsCompatible (htop : IsCompactElement (⊤ : L))
    {P : SubpcdLattice L} {lhd : StrongInclusion P} (hcompat : P.IsCompatible lhd) :
    RoundIdeal P lhd ≃o L where
  toFun := projFrameHom P lhd
  invFun z := ⨆ (a : P) (_ : (a : L) ≤ z), principal lhd a
  left_inv I := by
    have hle : ∀ I₁ I₂ : RoundIdeal P lhd,
        projFrameHom P lhd I₁ ≤ projFrameHom P lhd I₂ → I₁ ≤ I₂ := by
      intro I₁ I₂ h x hx
      rw [projFrameHom_apply, projFrameHom_apply] at h
      rw [mem_iff_compl_sup_sSup_eq_top htop] at hx ⊢
      exact top_unique (hx.symm.le.trans (sup_le_sup_left h (x : L)ᶜ))
    have heq := projFrameHom_biSup_le_eq hcompat (projFrameHom P lhd I)
    exact le_antisymm (hle _ _ heq.le) (hle _ _ heq.ge)
  right_inv z := projFrameHom_biSup_le_eq hcompat z
  map_rel_iff' {I J} := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ OrderHomClass.mono (projFrameHom P lhd) h⟩
    change projFrameHom P lhd I ≤ projFrameHom P lhd J at h
    rw [projFrameHom_apply, projFrameHom_apply] at h
    rw [mem_iff_compl_sup_sSup_eq_top htop] at hx ⊢
    exact top_unique (hx.symm.le.trans (sup_le_sup_left h (x : L)ᶜ))

/-- Compact regular representation (line 588): if `L` is a compact regular frame with suplattice
base `B`, then `L` is order-isomorphic to `RoundIdeal (SubpcdLattice.closure B)
(PcdLattice.strongInclusionLargestInterp)`. -/
noncomputable def orderIsoOfIsCompactOfIsRegular [IsRegularFrame L]
    (htop : IsCompactElement (⊤ : L)) {B : Set L} (hB : FormalTopology.IsSuplatticeBase B) :
    RoundIdeal (SubpcdLattice.closure B)
      (PcdLattice.strongInclusionLargestInterp (P := SubpcdLattice.closure B)) ≃o L :=
  orderIsoOfIsCompatible htop
    (SubpcdLattice.isCompatible_strongInclusionLargestInterp
      (IsStronglyRegularBasis.of_isCompact_of_isRegular_closure htop hB))

@[simp, grind =] theorem orderIsoOfIsCompactOfIsRegular_apply [IsRegularFrame L]
    (htop : IsCompactElement (⊤ : L)) {B : Set L} (hB : FormalTopology.IsSuplatticeBase B)
    (I : RoundIdeal (SubpcdLattice.closure B)
      (PcdLattice.strongInclusionLargestInterp (P := SubpcdLattice.closure B))) :
    orderIsoOfIsCompactOfIsRegular htop hB I = sSup {y : L | ∃ b ∈ I, (b : L) = y} := rfl

@[simp, grind =] theorem orderIsoOfIsCompactOfIsRegular_symm_apply [IsRegularFrame L]
    (htop : IsCompactElement (⊤ : L)) {B : Set L} (hB : FormalTopology.IsSuplatticeBase B)
    (z : L) :
    (orderIsoOfIsCompactOfIsRegular htop hB).symm z =
      ⨆ (a : SubpcdLattice.closure B) (_ : (a : L) ≤ z),
        principal PcdLattice.strongInclusionLargestInterp a := rfl

end Representation

end RoundIdeal

/-! ### Part 4: Family strong inclusions and single-map characterization -/

namespace SubpcdLattice
section Family
variable {L : Type*} [Order.Frame L] {ι : Type*} {M : ι → Type*} [∀ i, Order.Frame (M i)]

/-- The generating set `S_{\mathcal{F}} = S ∪ {f i b | i : ι, b ∈ B i}` inside `L`. -/
def familyGenSet (S : Set L) (B : ∀ i, Set (M i)) (f : ∀ i, FrameHom (M i) L) : Set L :=
  S ∪ {x : L | ∃ (i : ι) (b : M i), b ∈ B i ∧ f i b = x}
/-- Definitional equation for `Order.SubpcdLattice.familyGenSet`. -/
theorem familyGenSet_def (S : Set L) (B : ∀ i, Set (M i)) (f : ∀ i, FrameHom (M i) L) :
    familyGenSet S B f = S ∪ {x : L | ∃ (i : ι) (b : M i), b ∈ B i ∧ f i b = x} := rfl
@[simp, grind =] theorem mem_familyGenSet_iff {S : Set L} {B : ∀ i, Set (M i)}
    {f : ∀ i, FrameHom (M i) L} {x : L} :
    x ∈ familyGenSet S B f ↔ x ∈ S ∨ ∃ (i : ι) (b : M i), b ∈ B i ∧ f i b = x := Iff.rfl

/-- The sub-pcd-lattice `S_{\mathcal{F}}^*` generated by `S` and images `f i b` (`b ∈ B i`). -/
def familyClosure (S : Set L) (B : ∀ i, Set (M i)) (f : ∀ i, FrameHom (M i) L) :
    SubpcdLattice L :=
  closure (familyGenSet S B f)
/-- Definitional equation for `Order.SubpcdLattice.familyClosure`. -/
theorem familyClosure_def (S : Set L) (B : ∀ i, Set (M i)) (f : ∀ i, FrameHom (M i) L) :
    familyClosure S B f = closure (familyGenSet S B f) := rfl
/-- Every element of `S` lies in `familyClosure S B f`. -/
theorem mem_familyClosure_of_mem_set (S : Set L) (B : ∀ i, Set (M i))
    (f : ∀ i, FrameHom (M i) L) {x : L} (hx : x ∈ S) : x ∈ familyClosure S B f :=
  mem_closure_of_mem (Or.inl hx)
/-- Every image `f i b` for `b ∈ B i` lies in `familyClosure S B f`. -/
theorem mem_familyClosure_of_apply (S : Set L) (B : ∀ i, Set (M i))
    (f : ∀ i, FrameHom (M i) L) {i : ι} {b : M i} (hb : b ∈ B i) :
    f i b ∈ familyClosure S B f :=
  mem_closure_of_mem (Or.inr ⟨i, b, hb, rfl⟩)

end Family
end SubpcdLattice

namespace StrongInclusion

section Family
variable {L : Type*} [Order.Frame L] {ι : Type*} {M : ι → Type*} [∀ i, Order.Frame (M i)]

/-- Generating relation `{(f i b, f i a) | i : ι, b ∈ B i, a ∈ B i, b ≺ a}` on
`SubpcdLattice.familyClosure S B f`. -/
def familyRel (S : Set L) (B : ∀ i, Set (M i)) (f : ∀ i, FrameHom (M i) L)
    (x y : SubpcdLattice.familyClosure S B f) : Prop :=
  ∃ (i : ι) (b a : M i), b ∈ B i ∧ a ∈ B i ∧ Order.RatherBelow b a ∧
    f i b = (x : L) ∧ f i a = (y : L)
/-- Definitional equation for `Order.StrongInclusion.familyRel`. -/
theorem familyRel_def (S : Set L) (B : ∀ i, Set (M i)) (f : ∀ i, FrameHom (M i) L) :
    familyRel S B f = fun x y : SubpcdLattice.familyClosure S B f ↦
      ∃ (i : ι) (b a : M i), b ∈ B i ∧ a ∈ B i ∧ Order.RatherBelow b a ∧
        f i b = (x : L) ∧ f i a = (y : L) := rfl
@[simp, grind =] theorem familyRel_iff {S : Set L} {B : ∀ i, Set (M i)}
    {f : ∀ i, FrameHom (M i) L} {x y : SubpcdLattice.familyClosure S B f} :
    familyRel S B f x y ↔ ∃ (i : ι) (b a : M i), b ∈ B i ∧ a ∈ B i ∧
      Order.RatherBelow b a ∧ f i b = (x : L) ∧ f i a = (y : L) := Iff.rfl

/-- The strong inclusion `\lhd_{\mathcal{F}}` inductively generated on `S_{\mathcal{F}}^*` by a
family `f i : FrameHom (M i) L` with compact regular domains `M i` and sublattice bases `B i`. -/
def ofFamily [∀ i, IsRegularFrame (M i)] (htop : ∀ i, IsCompactElement (⊤ : M i))
    (S : Set L) (B : ∀ i, Set (M i)) (f : ∀ i, FrameHom (M i) L)
    (hBsub : ∀ i, IsSublattice (B i)) (hBbase : ∀ i, FormalTopology.IsSuplatticeBase (B i)) :
    StrongInclusion (SubpcdLattice.familyClosure S B f) :=
  StrongInclusion.inductive (familyRel S B f)
    (by
      rw [isInterpolative_iff]
      rintro x y ⟨i, b, a, hbB, haB, hba, hxb, hya⟩
      obtain ⟨p, q, hbp, hpq, hqa⟩ :=
        exists_ratherBelow_chain_of_ratherBelow_on_sublattice (htop i)
          (P := Sublattice.ofIsSublattice (B i) (hBsub i)) (hBbase i) ⟨a, haB⟩ ⟨b, hbB⟩ hba
      refine ⟨⟨f i q, SubpcdLattice.mem_familyClosure_of_apply S B f q.2⟩,
        ⟨i, b, q, hbB, q.2, hpq.mono hbp le_rfl, hxb, rfl⟩,
        ⟨i, q, a, q.2, haB, hqa, rfl, hya⟩⟩)
    (fun _ _ ⟨i, _, _, _, _, hba, hxb, hya⟩ ↦
      SubpcdLattice.ratherBelow_iff.mpr (hxb ▸ hya ▸ FrameHom.ratherBelow_map (f i) hba))

/-- Definitional characterization of `Order.StrongInclusion.ofFamily`. -/
theorem ofFamily_def [∀ i, IsRegularFrame (M i)] (htop : ∀ i, IsCompactElement (⊤ : M i))
    (S : Set L) (B : ∀ i, Set (M i)) (f : ∀ i, FrameHom (M i) L)
    (hBsub : ∀ i, IsSublattice (B i)) (hBbase : ∀ i, FormalTopology.IsSuplatticeBase (B i)) :
    (ofFamily htop S B f hBsub hBbase :
        SubpcdLattice.familyClosure S B f → SubpcdLattice.familyClosure S B f → Prop) =
      StrongInclusionGen (familyRel S B f) := rfl

/-- Every generating pair in `familyRel S B f` is related by `ofFamily`. -/
theorem familyRel_le_ofFamily [∀ i, IsRegularFrame (M i)]
    (htop : ∀ i, IsCompactElement (⊤ : M i)) (S : Set L) (B : ∀ i, Set (M i))
    (f : ∀ i, FrameHom (M i) L) (hBsub : ∀ i, IsSublattice (B i))
    (hBbase : ∀ i, FormalTopology.IsSuplatticeBase (B i)) :
    familyRel S B f ≤ ofFamily htop S B f hBsub hBbase := fun _ _ h ↦ .rel h

/-- `ofFamily` is the least strong inclusion on `familyClosure S B f` containing
`familyRel S B f`. -/
theorem ofFamily_le [∀ i, IsRegularFrame (M i)] (htop : ∀ i, IsCompactElement (⊤ : M i))
    (S : Set L) (B : ∀ i, Set (M i)) (f : ∀ i, FrameHom (M i) L)
    (hBsub : ∀ i, IsSublattice (B i)) (hBbase : ∀ i, FormalTopology.IsSuplatticeBase (B i))
    {s : StrongInclusion (SubpcdLattice.familyClosure S B f)}
    (hs : ∀ x y, familyRel S B f x y → s x y) :
    ofFamily htop S B f hBsub hBbase ≤ s := StrongInclusion.inductive_le _ _ hs

end Family

section SingleMap
variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Single-map specialization `\lhd_f` of `ofFamily` for a frame homomorphism `f : FrameHom M L`
with compact regular domain `M` and sublattice base `B_M`. -/
def ofSingleMap [IsRegularFrame M] (htop : IsCompactElement (⊤ : M)) (S : Set L)
    (B_M : Set M) (f : FrameHom M L) (hBM_sub : IsSublattice B_M)
    (hBM_base : FormalTopology.IsSuplatticeBase B_M) :
    StrongInclusion (SubpcdLattice.familyClosure S (fun _ : Unit ↦ B_M) (fun _ ↦ f)) :=
  ofFamily (fun _ ↦ htop) S (fun _ : Unit ↦ B_M) (fun _ ↦ f) (fun _ ↦ hBM_sub) (fun _ ↦ hBM_base)

/-- Definitional characterization of `Order.StrongInclusion.ofSingleMap`. -/
theorem ofSingleMap_def [IsRegularFrame M] (htop : IsCompactElement (⊤ : M)) (S : Set L)
    (B_M : Set M) (f : FrameHom M L) (hBM_sub : IsSublattice B_M)
    (hBM_base : FormalTopology.IsSuplatticeBase B_M) :
    (ofSingleMap htop S B_M f hBM_sub hBM_base :
        SubpcdLattice.familyClosure S (fun _ : Unit ↦ B_M) (fun _ ↦ f) →
          SubpcdLattice.familyClosure S (fun _ : Unit ↦ B_M) (fun _ ↦ f) → Prop) =
      StrongInclusionGen (familyRel S (fun _ : Unit ↦ B_M) (fun _ ↦ f)) := rfl

/-- Explicit characterization of the single-map strong inclusion `\lhd_f`: `x \lhd_f y` if and
only if `(x : L) ≤ f b` and `f a ≤ (y : L)`
for some `a, b ∈ B_M` with `b ≺ a`. Holds without assuming `f` preserves pseudocomplements, via
three-step interpolation on `B_M`. -/
theorem ofSingleMap_iff [IsRegularFrame M] (htop : IsCompactElement (⊤ : M)) (S : Set L)
    {B_M : Set M} (f : FrameHom M L) (hBM_pcd : IsSubPcdLattice B_M)
    (hBM_base : FormalTopology.IsSuplatticeBase B_M)
    (x y : SubpcdLattice.familyClosure S (fun _ : Unit ↦ B_M) (fun _ ↦ f)) :
    ofSingleMap htop S B_M f hBM_pcd.isSublattice hBM_base x y ↔
      ∃ b a : M, b ∈ B_M ∧ a ∈ B_M ∧ Order.RatherBelow b a ∧ (x : L) ≤ f b ∧ f a ≤ (y : L) := by
  let P := SubpcdLattice.familyClosure S (fun _ : Unit ↦ B_M) (fun _ ↦ f)
  let s := ofSingleMap htop S B_M f hBM_pcd.isSublattice hBM_base
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hgen : StrongInclusionGen (familyRel S (fun _ : Unit ↦ B_M) (fun _ ↦ f)) x y := h
    let T : P → P → Prop := fun u v ↦
      ∃ b a : M, b ∈ B_M ∧ a ∈ B_M ∧ Order.RatherBelow b a ∧ (u : L) ≤ f b ∧ f a ≤ (v : L)
    refine strongInclusionGen_le_of_closed (P := P)
      (R := familyRel S (fun _ : Unit ↦ B_M) (fun _ ↦ f)) (S := T) ?_ ?_ ?_ ?_ ?_ ?_ ?_ x y hgen
    · rintro u v ⟨_, b, a, hbB, haB, hba, hbu, hav⟩
      exact ⟨b, a, hbB, haB, hba, hbu.ge, hav.le⟩
    · exact ⟨⊥, ⊥, hBM_pcd.bot_mem, hBM_pcd.bot_mem, Order.bot_ratherBelow ⊥, bot_le,
        (map_bot f).le⟩
    · exact ⟨⊤, ⊤, hBM_pcd.top_mem, hBM_pcd.top_mem, Order.ratherBelow_top ⊤,
        (map_top f).ge, le_top⟩
    · rintro u₁ u₂ v₂ v₁ hu ⟨b, a, hbB, haB, hba, hbu, hav⟩ hv
      exact ⟨b, a, hbB, haB, hba, (Subtype.coe_le_coe.mpr hu).trans hbu,
        hav.trans (Subtype.coe_le_coe.mpr hv)⟩
    · rintro u v₁ v₂ ⟨b₁, a₁, hb₁, ha₁, h₁, hbu₁, hav₁⟩ ⟨b₂, a₂, hb₂, ha₂, h₂, hbu₂, hav₂⟩
      refine ⟨b₁ ⊓ b₂, a₁ ⊓ a₂, hBM_pcd.inf_mem hb₁ hb₂, hBM_pcd.inf_mem ha₁ ha₂,
        (h₁.mono inf_le_left le_rfl).inf_right (h₂.mono inf_le_right le_rfl), ?_, ?_⟩
      · rw [map_inf]; exact le_inf hbu₁ hbu₂
      · rw [SubpcdLattice.val_inf, map_inf]; exact inf_le_inf hav₁ hav₂
    · rintro u₁ u₂ v ⟨b₁, a₁, hb₁, ha₁, h₁, hbu₁, hav₁⟩ ⟨b₂, a₂, hb₂, ha₂, h₂, hbu₂, hav₂⟩
      refine ⟨b₁ ⊔ b₂, a₁ ⊔ a₂, hBM_pcd.sup_mem hb₁ hb₂, hBM_pcd.sup_mem ha₁ ha₂,
        (h₁.mono le_rfl le_sup_left).sup_left (h₂.mono le_rfl le_sup_right), ?_, ?_⟩
      · rw [SubpcdLattice.val_sup, map_sup]; exact sup_le_sup hbu₁ hbu₂
      · rw [map_sup]; exact sup_le hav₁ hav₂
    · rintro u v ⟨b, a, hbB, haB, hba, hbu, hav⟩
      obtain ⟨p, d, hbp, hpd, hda⟩ := exists_ratherBelow_chain_of_ratherBelow_on_sublattice htop
        (P := Sublattice.ofIsSublattice B_M hBM_pcd.isSublattice) hBM_base ⟨a, haB⟩ ⟨b, hbB⟩ hba
      have hbd : Order.RatherBelow b d := hpd.mono hbp le_rfl
      obtain ⟨q, c, hbq, hqc, hcd⟩ := exists_ratherBelow_chain_of_ratherBelow_on_sublattice htop
        (P := Sublattice.ofIsSublattice B_M hBM_pcd.isSublattice) hBM_base d ⟨b, hbB⟩ hbd
      refine ⟨(d : M)ᶜ, (c : M)ᶜ, hBM_pcd.compl_mem d.2, hBM_pcd.compl_mem c.2, ?_, ?_, ?_⟩
      · exact Order.ratherBelow_iff.mpr (PcdLattice.ratherBelow_iff.mp
          (PcdLattice.RatherBelow.compl (P := M) (PcdLattice.ratherBelow_iff.mpr
            (Order.ratherBelow_iff.mp hcd))))
      · rw [SubpcdLattice.val_compl]
        have htop_d : f (d : M)ᶜ ⊔ (v : L) = ⊤ := by
          have hf_top : f (d : M)ᶜ ⊔ f a = ⊤ := by
            rw [← map_sup, Order.ratherBelow_iff.mp hda, map_top]
          exact top_unique (hf_top.symm.le.trans (sup_le_sup_left hav _))
        calc ((v : L)ᶜ) = (v : L)ᶜ ⊓ (f (d : M)ᶜ ⊔ (v : L)) := by rw [htop_d, inf_top_eq]
          _ = ((v : L)ᶜ ⊓ f (d : M)ᶜ) ⊔ ((v : L)ᶜ ⊓ (v : L)) := inf_sup_left _ _ _
          _ = (v : L)ᶜ ⊓ f (d : M)ᶜ := by rw [compl_inf_eq_bot, sup_bot_eq]
          _ ≤ f (d : M)ᶜ := inf_le_right
      · rw [SubpcdLattice.val_compl]
        have hcb : (c : M)ᶜ ≤ bᶜ := compl_anti (hbq.trans hqc.le)
        exact (OrderHomClass.mono f hcb).trans ((FrameHom.map_compl_le f b).trans (compl_anti hbu))
  · rintro ⟨b, a, hbB, haB, hba, hxb, hay⟩
    let b' : P := ⟨f b, SubpcdLattice.mem_familyClosure_of_apply S
      (fun _ : Unit ↦ B_M) (fun _ ↦ f) (i := ()) hbB⟩
    let a' : P := ⟨f a, SubpcdLattice.mem_familyClosure_of_apply S
      (fun _ : Unit ↦ B_M) (fun _ ↦ f) (i := ()) haB⟩
    exact s.mono hxb (familyRel_le_ofFamily (fun _ ↦ htop) S (fun _ : Unit ↦ B_M) (fun _ ↦ f)
      (fun _ ↦ hBM_pcd.isSublattice) (fun _ ↦ hBM_base) b' a'
      ⟨(), b, a, hbB, haB, hba, rfl, rfl⟩) hay

end SingleMap

/-! ### Part 5: Least ambient extension `\overline{\lhd}` and `IsFiner` (lines 819--821) -/

section AmbientExtension
variable {L : Type*} [Order.Frame L]

/-- The ambient composite extension `\overline{\lhd} = \le \circ \lhd \circ \le` on `L`
associated to a strong inclusion `lhd` on a sub-pcd-lattice `P : SubpcdLattice L`. -/
def extRel (P : SubpcdLattice L) (lhd : StrongInclusion P) (x y : L) : Prop :=
  ∃ a b : P, x ≤ (a : L) ∧ lhd a b ∧ (b : L) ≤ y
/-- Definitional equation for `Order.StrongInclusion.extRel`. -/
theorem extRel_def (P : SubpcdLattice L) (lhd : StrongInclusion P) :
    extRel P lhd = fun x y : L ↦ ∃ a b : P, x ≤ (a : L) ∧ lhd a b ∧ (b : L) ≤ y := rfl
@[simp, grind =] theorem extRel_iff {P : SubpcdLattice L} {lhd : StrongInclusion P} {x y : L} :
    extRel P lhd x y ↔ ∃ a b : P, x ≤ (a : L) ∧ lhd a b ∧ (b : L) ≤ y := Iff.rfl

/-- `extRel P lhd` satisfies all seven strong-inclusion axioms on the ambient frame `L`. -/
theorem isStrongInclusion_extRel (P : SubpcdLattice L) (lhd : StrongInclusion P) :
    IsStrongInclusion (extRel P lhd) := by
  refine ⟨⟨⟨⊥, ⊥, le_rfl, lhd.bot_bot, le_rfl⟩, ⟨⊤, ⊤, le_rfl, lhd.top_top, le_rfl⟩⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x a b y hx ⟨a', b', ha, hab, hb⟩ hy
    exact ⟨a', b', hx.trans ha, hab, hb.trans hy⟩
  · rintro x y₁ y₂ ⟨a₁, b₁, hx₁, h₁, hy₁⟩ ⟨a₂, b₂, hx₂, h₂, hy₂⟩
    refine ⟨a₁ ⊓ a₂, b₁ ⊓ b₂, ?_, ?_, ?_⟩
    · rw [SubpcdLattice.val_inf]; exact le_inf hx₁ hx₂
    · exact lhd.inf_right (lhd.mono inf_le_left h₁ le_rfl) (lhd.mono inf_le_right h₂ le_rfl)
    · rw [SubpcdLattice.val_inf]; exact inf_le_inf hy₁ hy₂
  · rintro x₁ x₂ y ⟨a₁, b₁, hx₁, h₁, hy₁⟩ ⟨a₂, b₂, hx₂, h₂, hy₂⟩
    refine ⟨a₁ ⊔ a₂, b₁ ⊔ b₂, ?_, ?_, ?_⟩
    · rw [SubpcdLattice.val_sup]; exact sup_le_sup hx₁ hx₂
    · exact lhd.sup_left (lhd.mono le_rfl h₁ le_sup_left) (lhd.mono le_rfl h₂ le_sup_right)
    · rw [SubpcdLattice.val_sup]; exact sup_le hy₁ hy₂
  · rintro x y ⟨a, b, hx, hab, hy⟩
    refine ⟨bᶜ, aᶜ, ?_, lhd.compl hab, ?_⟩
    · rw [SubpcdLattice.val_compl]; exact compl_anti hy
    · rw [SubpcdLattice.val_compl]; exact compl_anti hx
  · rintro x y ⟨a, b, hx, hab, hy⟩
    have hrb : Order.RatherBelow (a : L) (b : L) :=
      SubpcdLattice.ratherBelow_iff.mp (lhd.ratherBelow hab)
    exact PcdLattice.ratherBelow_iff.mpr (Order.ratherBelow_iff.mp (hrb.mono hx hy))
  · rw [isInterpolative_iff]
    rintro x y ⟨a, b, hx, hab, hy⟩
    obtain ⟨c, hac, hcb⟩ := lhd.interpolates hab
    exact ⟨(c : L), ⟨a, c, hx, hac, le_rfl⟩, ⟨c, b, le_rfl, hcb, hy⟩⟩

/-- Bundled ambient strong inclusion `\overline{\lhd}` on `L` extending `lhd` on `P`. -/
def extension (P : SubpcdLattice L) (lhd : StrongInclusion P) : StrongInclusion L :=
  ⟨extRel P lhd, isStrongInclusion_extRel P lhd⟩
@[simp, grind =] theorem extension_apply (P : SubpcdLattice L) (lhd : StrongInclusion P)
    (x y : L) : extension P lhd x y ↔ ∃ a b : P, x ≤ (a : L) ∧ lhd a b ∧ (b : L) ≤ y := Iff.rfl

/-- `extRel P lhd` restricts back to `lhd` on elements of `P`. -/
theorem extRel_coe_iff (P : SubpcdLattice L) (lhd : StrongInclusion P) (a b : P) :
    extRel P lhd (a : L) (b : L) ↔ lhd a b :=
  ⟨fun ⟨_, _, hau, huv, hvb⟩ ↦ lhd.mono hau huv hvb, fun h ↦ ⟨a, b, le_rfl, h, le_rfl⟩⟩

/-- Minimality of `extRel P lhd` among relations on `L` satisfying `IsStrongInclusion` and
extending `lhd`. -/
theorem extRel_le_of_isStrongInclusion {P : SubpcdLattice L} {lhd : StrongInclusion P}
    {S : L → L → Prop} (hS : IsStrongInclusion S) (hext : ∀ a b : P, lhd a b → S (a : L) (b : L)) :
    extRel P lhd ≤ S := fun _ _ ⟨a, b, hx, hab, hy⟩ ↦ hS.2.1 hx (hext a b hab) hy

/-- Minimality of `StrongInclusion.extension P lhd` among ambient strong inclusions extending
`lhd`. -/
theorem extension_le {P : SubpcdLattice L} {lhd : StrongInclusion P} {S : StrongInclusion L}
    (hext : ∀ a b : P, lhd a b → S (a : L) (b : L)) : extension P lhd ≤ S :=
  fun x y h ↦ extRel_le_of_isStrongInclusion S.isStrongInclusion hext x y h

/-- A strong inclusion `lhd` on `P : SubpcdLattice L` is *finer than `f⁻ × f⁻[≺]`* for a frame
homomorphism `f : FrameHom L' L` (representing a locale map `L → L'`) if `Order.RatherBelow y x`
implies `∃ p p' : P, f y ≤ (p : L) ∧ lhd p p' ∧ (p' : L) ≤ f x`. -/
def IsFiner {P : SubpcdLattice L} (lhd : StrongInclusion P) {L' : Type*} [Order.Frame L']
    (f : FrameHom L' L) : Prop :=
  ∀ ⦃y x : L'⦄, Order.RatherBelow y x → ∃ p p' : P, f y ≤ (p : L) ∧ lhd p p' ∧ (p' : L) ≤ f x
/-- Definitional equation for `Order.StrongInclusion.IsFiner`. -/
theorem isFiner_def {P : SubpcdLattice L} (lhd : StrongInclusion P) {L' : Type*} [Order.Frame L']
    (f : FrameHom L' L) :
    lhd.IsFiner f = (∀ ⦃y x : L'⦄, Order.RatherBelow y x →
      ∃ p p' : P, f y ≤ (p : L) ∧ lhd p p' ∧ (p' : L) ≤ f x) := rfl
@[simp, grind =] theorem isFiner_iff {P : SubpcdLattice L} {lhd : StrongInclusion P}
    {L' : Type*} [Order.Frame L'] {f : FrameHom L' L} :
    lhd.IsFiner f ↔ ∀ ⦃y x : L'⦄, Order.RatherBelow y x →
      ∃ p p' : P, f y ≤ (p : L) ∧ lhd p p' ∧ (p' : L) ≤ f x := Iff.rfl

/-- Equivalence between `IsFiner` and `f⁻ × f⁻[≺] ⊆ \overline{\lhd}` (lines 820--821). -/
theorem isFiner_iff_ratherBelow_map_le_extRel {P : SubpcdLattice L} {lhd : StrongInclusion P}
    {L' : Type*} [Order.Frame L'] {f : FrameHom L' L} :
    lhd.IsFiner f ↔ ∀ ⦃y x : L'⦄, Order.RatherBelow y x → extRel P lhd (f y) (f x) := Iff.rfl

end AmbientExtension
end StrongInclusion

/-! ### Part 6: Nontrivial positive and sharpness witnesses -/

section StrongInclusionWitnesses

/-- Positive witness on `Bool`: `PcdLattice.strongInclusionLargestInterp` on
`⊤ : SubpcdLattice Bool` is compatible with `Bool`, and `Bool` is order-isomorphic to its frame of
round ideals. -/
theorem bool_compatible_and_roundIdeal_iso :
    (⊤ : SubpcdLattice Bool).IsCompatible
        (PcdLattice.strongInclusionLargestInterp (P := (⊤ : SubpcdLattice Bool))) ∧
      Nonempty (RoundIdeal (SubpcdLattice.closure (Set.univ : Set Bool))
        (PcdLattice.strongInclusionLargestInterp
          (P := SubpcdLattice.closure (Set.univ : Set Bool))) ≃o Bool) := by
  have hreg : IsStronglyRegularBasis ((⊤ : SubpcdLattice Bool) : Set Bool) := by
    simpa using isStronglyRegularBasis_univ_bool
  exact ⟨SubpcdLattice.isCompatible_strongInclusionLargestInterp hreg,
    ⟨RoundIdeal.orderIsoOfIsCompactOfIsRegular (IsCompactElement.of_wellFoundedGT (⊤ : Bool))
      FormalTopology.isSuplatticeBase_univ⟩⟩

/-- Separation witness on `Bool × Bool`: the least strong inclusion `⊥` is strictly smaller than
`PcdLattice.strongInclusionLargestInterp`. -/
theorem bot_lt_strongInclusionLargestInterp_bool_prod :
    (⊥ : StrongInclusion (Bool × Bool)) < PcdLattice.strongInclusionLargestInterp := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem : PcdLattice.strongInclusionLargestInterp (false, true) (false, true) := by
    let Y : Bool × Bool → Bool × Bool → Prop := fun a b ↦ a = b
    have hYR : Y ≤ PcdLattice.RatherBelow := by
      rintro ⟨a, b⟩ _ rfl; rw [PcdLattice.ratherBelow_iff]; cases a <;> cases b <;> decide
    have hYI : IsInterpolative Y := by
      rw [isInterpolative_iff]; rintro a _ rfl; exact ⟨a, rfl, rfl⟩
    exact le_largestInterpolative hYR hYI (false, true) (false, true) rfl
  have hbot : (⊥ : StrongInclusion (Bool × Bool)) (false, true) (false, true) := by
    rw [h]; exact hmem
  rw [StrongInclusion.bot_apply] at hbot
  rcases hbot with h0 | h1
  · exact absurd (congrArg Prod.snd h0) (by decide)
  · exact absurd (congrArg Prod.fst h1) (by decide)

/-- Sharpness witness for `StrongInclusion.ofSingleMap_iff`: `{true} : Set Bool` is a sublattice
and suplattice base of `Bool` (not a sub-pcd-lattice), and `ofSingleMap` relates `⊥` to `⊥` even
though no elements of `{true}` witness it. -/
theorem ofSingleMap_singleton_true_bool_not_explicit :
    let B : Set Bool := {true}
    let hsub : IsSublattice B := ⟨fun _ ha _ hb ↦ by
      simp [B, Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb],
      fun _ ha _ hb ↦ by simp [B, Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]⟩
    let hbase : FormalTopology.IsSuplatticeBase B :=
      FormalTopology.isSuplatticeBase_singleton_true_bool.2
    let P := SubpcdLattice.familyClosure (∅ : Set Bool) (fun _ : Unit ↦ B)
      (fun _ ↦ FrameHom.id Bool)
    StrongInclusion.ofSingleMap (IsCompactElement.of_wellFoundedGT (⊤ : Bool)) ∅ B
        (FrameHom.id Bool) hsub hbase (⊥ : P) ⊥ ∧
      ¬ ∃ b a : Bool, b ∈ B ∧ a ∈ B ∧ Order.RatherBelow b a ∧
        ((⊥ : P) : Bool) ≤ FrameHom.id Bool b ∧ FrameHom.id Bool a ≤ ((⊥ : P) : Bool) := by
  refine ⟨StrongInclusion.bot_bot _, ?_⟩
  rintro ⟨_, a, _, haB, _, _, ha_le⟩
  have ha_true : a = true := haB
  subst ha_true
  exact absurd ha_le (by decide)

/-- Positive representation witness on `TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)`: the compact
regular frame of open subsets of `[0, 1]` is order-isomorphic to the round ideal frame over
`SubpcdLattice.closure Set.univ`. -/
theorem nonempty_roundIdeal_orderIso_opens_Icc_real :
    Nonempty (RoundIdeal (SubpcdLattice.closure (Set.univ : Set (TopologicalSpace.Opens
      (Set.Icc (0 : ℝ) 1)))) (PcdLattice.strongInclusionLargestInterp
        (P := SubpcdLattice.closure (Set.univ : Set (TopologicalSpace.Opens
          (Set.Icc (0 : ℝ) 1))))) ≃o TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)) := by
  have hcr := isRegularFrame_and_isCompactElement_top_opens_Icc_real
  exact ⟨@RoundIdeal.orderIsoOfIsCompactOfIsRegular _ _ hcr.1 hcr.2 _
    FormalTopology.isSuplatticeBase_univ⟩

/-- Positive separation witness on `TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)`: `U₁ = [0, 1/2)`
and `U₂ = [0, 3/4)` satisfy `strongInclusionLargestInterp U₁ U₂` while failing `(⊥ :
StrongInclusion _) U₁ U₂`, yielding a strictly proper non-bottom principal round ideal. -/
theorem strongInclusion_witness_opens_Icc_real :
    ∃ (U₁ U₂ : TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1)),
      ¬ (⊥ : StrongInclusion (TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1))) U₁ U₂ ∧
      PcdLattice.strongInclusionLargestInterp U₁ U₂ ∧
      (⊥ : RoundIdeal (TopologicalSpace.Opens (Set.Icc (0 : ℝ) 1))
        PcdLattice.strongInclusionLargestInterp) <
        RoundIdeal.principal PcdLattice.strongInclusionLargestInterp U₂ ∧
      RoundIdeal.principal PcdLattice.strongInclusionLargestInterp U₂ < ⊤ := by
  let X := Set.Icc (0 : ℝ) 1
  let U₁ : TopologicalSpace.Opens X :=
    ⟨{x : X | (x : ℝ) < 1 / 2}, isOpen_Iio.preimage continuous_subtype_val⟩
  let U₂ : TopologicalSpace.Opens X :=
    ⟨{x : X | (x : ℝ) < 3 / 4}, isOpen_Iio.preimage continuous_subtype_val⟩
  have hcr := isRegularFrame_and_isCompactElement_top_opens_Icc_real
  have hinterp : IsInterpolative (PcdLattice.RatherBelow (P := TopologicalSpace.Opens X)) := by
    rw [isInterpolative_iff]
    intro a b hab
    have hab' : Order.RatherBelow a b :=
      Order.ratherBelow_iff.mpr (PcdLattice.ratherBelow_iff.mp hab)
    obtain ⟨p, q, hap, hpq, hqb⟩ := @exists_ratherBelow_chain_of_ratherBelow_on_sublattice _ _ hcr.1
      hcr.2 (⊤ : Sublattice (TopologicalSpace.Opens X)) FormalTopology.isSuplatticeBase_univ
      ⟨b, trivial⟩ ⟨a, trivial⟩ hab'
    exact ⟨(q : TopologicalSpace.Opens X),
      PcdLattice.ratherBelow_iff.mpr (Order.ratherBelow_iff.mp (hpq.mono hap le_rfl)),
      PcdLattice.ratherBelow_iff.mpr (Order.ratherBelow_iff.mp hqb)⟩
  have hrb12 : PcdLattice.RatherBelow U₁ U₂ := by
    rw [PcdLattice.ratherBelow_iff, ← Order.ratherBelow_iff,
      TopologicalSpace.Opens.ratherBelow_iff]
    have hcl : closure (U₁ : Set X) ⊆ {x : X | (x : ℝ) ≤ 1 / 2} :=
      closure_minimal (fun _ (hx : (_ : ℝ) < 1 / 2) ↦ le_of_lt hx)
        (isClosed_Iic.preimage continuous_subtype_val)
    exact hcl.trans fun _ (hx : (_ : ℝ) ≤ 1 / 2) ↦ lt_of_le_of_lt hx (by norm_num)
  have hsi12 : PcdLattice.strongInclusionLargestInterp U₁ U₂ := by
    rw [PcdLattice.strongInclusionLargestInterp_apply]
    exact le_largestInterpolative le_rfl hinterp U₁ U₂ hrb12
  have hU₁_ne : U₁ ≠ ⊥ := by
    intro h
    have h0 : (⟨0, le_rfl, zero_le_one⟩ : X) ∈ U₁ := by change (0 : ℝ) < 1 / 2; norm_num
    rw [h] at h0; exact h0
  have hU₂_ne : U₂ ≠ ⊤ := by
    intro h
    have h1 : (⟨1, zero_le_one, le_rfl⟩ : X) ∈ U₂ := h ▸ trivial
    change (1 : ℝ) < 3 / 4 at h1; norm_num at h1
  have hnot_bot : ¬ (⊥ : StrongInclusion (TopologicalSpace.Opens X)) U₁ U₂ := by
    rw [StrongInclusion.bot_apply]; rintro (h | h) <;> first | exact hU₁_ne h | exact hU₂_ne h
  refine ⟨U₁, U₂, hnot_bot, hsi12, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun heq ↦ ?_
    have hmem : U₁ ∈ RoundIdeal.principal
        (PcdLattice.strongInclusionLargestInterp (P := TopologicalSpace.Opens X)) U₂ := hsi12
    rw [← heq, RoundIdeal.mem_bot] at hmem; exact hU₁_ne hmem
  · refine lt_of_le_of_ne le_top fun heq ↦ ?_
    have hmem : (⊤ : TopologicalSpace.Opens X) ∈ RoundIdeal.principal
        (PcdLattice.strongInclusionLargestInterp (P := TopologicalSpace.Opens X)) U₂ := by
      rw [heq]; exact RoundIdeal.mem_top _
    exact hU₂_ne (top_unique (PcdLattice.strongInclusionLargestInterp.le hmem))

end StrongInclusionWitnesses

end Order
end Papers.arxiv_2105_07457

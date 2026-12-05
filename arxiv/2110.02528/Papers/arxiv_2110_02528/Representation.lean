module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Lluis Godo, Paula
   Menchón, Ricardo O. Rodriguez, "Algebras and relational frames for G\"{o}del modal logic and
   some of its extensions", arXiv:2110.02528, https://arxiv.org/abs/2110.02528. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02528.Defs
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Birkhoff

/-!
# Gödel Algebras with Operators: Finite Representation via Forest Frames (`arXiv:2110.02528`)

Formalizes Sections 2 and 3 of Flaminio, Godo, Menchón, and Rodriguez, *Algebras and relational
frames for Gödel modal logic and some of its extensions* (`arXiv:2110.02528`):
1. Prime filters, co-filters, ideal complements, principal prime filters from sup-irreducible
   elements, and finite Gödel–forest order representation.
2. The 6-element 1-generated free Gödel algebra `FreeGodel1`, its 3-element forest spectrum, and
   explicit verification of its 6 subforests.
3. Modal preimages (`boxPreimage_isFilter`, `diamondPreimage_isCoFilterLaws`, and repaired
   `diamondPreimage_isCoFilter_iff`), canonical forest frames and complex algebras, the
   Jónsson–Tarski isomorphism `canonReprEquiv`, and subclass closure `repr_mem_of_isoClosed`.

## Main declarations

- `Papers.arxiv_2110_02528.isCoFilter_compl_ideal`,
  `Papers.arxiv_2110_02528.isPrime_iff_isCoFilter`,
  `Papers.arxiv_2110_02528.isPrime_iff_exists_principal_supIrred`,
  `Papers.arxiv_2110_02528.lemma1_reprOrderIso`,
  `Papers.arxiv_2110_02528.lemma1_spectrum_forest_godel`,
  `Papers.arxiv_2110_02528.FreeGodel1`
- `Papers.arxiv_2110_02528.boxPreimage_isFilter`,
  `Papers.arxiv_2110_02528.diamondPreimage_isCoFilterLaws`,
  `Papers.arxiv_2110_02528.diamondPreimage_isCoFilter_iff`,
  `Papers.arxiv_2110_02528.exists_isPrime_not_isCoFilter_diamondPreimage`
- `Papers.arxiv_2110_02528.hasMonoFirst_canonicalBoxRel`,
  `Papers.arxiv_2110_02528.hasAntiFirst_canonicalDiamondRel`,
  `Papers.arxiv_2110_02528.canonicalForestFrame_isForestFrame`,
  `Papers.arxiv_2110_02528.canonicalComplexAlgebra`,
  `Papers.arxiv_2110_02528.isGodelAlgebra_complexHeytingModalAlgebra`
- `Papers.arxiv_2110_02528.toLowerSetSpectrum_box`,
  `Papers.arxiv_2110_02528.toLowerSetSpectrum_diamond_of_supIrred`,
  `Papers.arxiv_2110_02528.toLowerSetSpectrum_diamond`,
  `Papers.arxiv_2110_02528.canonReprEquiv`,
  `Papers.arxiv_2110_02528.repr_mem_of_isoClosed`

## Source correspondence

`Capitulov2_6.tex` (lines 100–467, `arXiv:2110.02528`):
Section 2 (``, ``, ``, ``)
and Section 3 (``, ``, ``, ``,
``, ``, ``, ``,
``, ``).

## Formalization Notes

In Section 3 (`` part (2)), `diamond ⁻¹' P` is claimed to be a co-filter for
every prime filter `P`; when `diamond ⊤ ∉ P`, `diamond ⁻¹' P` is empty
(`diamondPreimage_isCoFilterLaws` still holds, `diamondPreimage_isCoFilter_iff` gives the exact
`diamond ⊤ ∈ P` condition, and `exists_isPrime_not_isCoFilter_diamondPreimage` witnesses failure).
-/

@[expose] public section

namespace Papers.arxiv_2110_02528

open HeytingAlgebra HeytingModalAlgebra

/-! ### Prime filters, co-filters, and finite Gödel representations -/

/-- The complement of any proper co-filter in a join-semilattice is an order ideal (downward closed,
nonempty, and upward directed / sup-closed). -/
theorem isCoFilter_compl_ideal {A : Type*} [SemilatticeSup A] {h : Set A}
    (hproper : h ≠ Set.univ) (hcof : IsCoFilter A h) : Order.IsIdeal hᶜ :=
  have ⟨_, hup, hprime⟩ := isCoFilter_iff.mp hcof
  { IsLowerSet := fun _ _ hyx hx hy ↦ hx (hup hyx hy)
    Nonempty := Set.nonempty_compl.mpr hproper
    Directed := fun x hx y hy ↦ ⟨x ⊔ y, fun hxy ↦ (hprime hxy).elim hx hy,
      le_sup_left, le_sup_right⟩ }

/-- The complement of a co-filter in a join-semilattice is closed under binary joins. -/
lemma isCoFilter_compl_sup_mem {A : Type*} [SemilatticeSup A] {h : Set A}
    (hcof : IsCoFilter A h) {x y : A} (hx : x ∉ h) (hy : y ∉ h) : x ⊔ y ∉ h :=
  fun hxy ↦ ((isCoFilter_iff.mp hcof).2.2 hxy).elim hx hy

/-- An order filter `P` in a join-semilattice is prime if and only if it is proper and a
co-filter. -/
theorem isPrime_iff_isCoFilter {A : Type*} [SemilatticeSup A] {P : Order.PFilter A} :
    P.IsPrime ↔ (P : Set A) ≠ Set.univ ∧ IsCoFilter A (P : Set A) := by
  refine ⟨fun hP ↦ ⟨?_, ?_⟩, fun ⟨hproper, hcof⟩ ↦ ⟨isCoFilter_compl_ideal hproper hcof⟩⟩
  · exact Set.nonempty_compl.mp hP.compl_ideal.Nonempty
  · let _ : P.IsPrime := hP
    exact isCoFilter_iff.mpr ⟨P.nonempty, fun _ _ hxy hx ↦ P.mem_of_le hxy hx,
      fun _ _ hxy ↦ Order.PFilter.sup_mem_iff.mp hxy⟩

/-- In a finite distributive lattice with bottom, an order filter is prime if and only if it is the
principal filter generated by some sup-irreducible element. -/
theorem isPrime_iff_exists_principal_supIrred {A : Type*} [DistribLattice A] [OrderBot A]
    [Finite A] {P : Order.PFilter A} :
    P.IsPrime ↔ ∃ a : A, SupIrred a ∧ P = Order.PFilter.principal a := by
  refine ⟨fun hP ↦ ?_, fun ⟨a, ha, hP⟩ ↦ hP ▸ Order.PFilter.isPrime_principal_of_supIrred ha⟩
  classical
  let _ : P.IsPrime := hP; let _ : Fintype A := Fintype.ofFinite A
  let S : Finset A := Finset.univ.filter (· ∈ P)
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := P.nonempty; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  let a : A := S.inf' hSne id
  have haP : a ∈ P := Finset.inf'_mem (P : Set A) (fun _ hx _ hy ↦ P.inf_mem hx hy) S hSne id
    fun _ hx ↦ (Finset.mem_filter.mp hx).2
  have ha_le : ∀ {x : A}, x ∈ P → a ≤ x := fun hx ↦
    Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  refine ⟨a, ⟨fun hmin ↦ P.bot_notMem (hmin.eq_bot ▸ haP), fun b c hbc ↦ ?_⟩, ?_⟩
  · rcases Order.PFilter.sup_mem_iff.mp (hbc ▸ haP) with hb | hc
    · exact Or.inl (le_antisymm (hbc ▸ le_sup_left) (ha_le hb))
    · exact Or.inr (le_antisymm (hbc ▸ le_sup_right) (ha_le hc))
  · ext x; rw [SetLike.mem_coe, SetLike.mem_coe, Order.PFilter.mem_principal]
    exact ⟨ha_le, fun hax ↦ P.mem_of_le hax haP⟩

/-- Representation order isomorphism sending a finite Heyting (and in particular Gödel) algebra `A`
to the subforest algebra `LowerSet (HeytingSpectrum A)ᵒᵈ`. -/
noncomputable def lemma1_reprOrderIso (A : Type*) [HeytingAlgebra A] [Finite A] :
    A ≃o LowerSet (HeytingSpectrum A)ᵒᵈ :=
  HeytingAlgebra.lowerSetReprOrderIso A

/-- Evaluation of `lemma1_reprOrderIso` coincides with `HeytingAlgebra.toLowerSetSpectrum`. -/
@[simp, grind =]
lemma lemma1_reprOrderIso_apply {A : Type*} [HeytingAlgebra A] [Finite A] (a : A) :
    lemma1_reprOrderIso A a = HeytingAlgebra.toLowerSetSpectrum a := rfl

/-- For any Gödel algebra `A`, the prime-filter spectrum `(HeytingSpectrum A)ᵒᵈ` is a forest poset
and `LowerSet (HeytingSpectrum A)ᵒᵈ` is a Gödel algebra. -/
theorem lemma1_spectrum_forest_godel (A : Type*) [HeytingAlgebra A]
    [HeytingAlgebra.IsGodelAlgebra A] :
    Order.IsForestPoset (HeytingSpectrum A)ᵒᵈ ∧
      HeytingAlgebra.IsGodelAlgebra (LowerSet (HeytingSpectrum A)ᵒᵈ) :=
  ⟨HeytingSpectrum.isForestPoset_orderDual A,
    LowerSet.isGodelAlgebra_iff_isForestPoset.mpr (HeytingSpectrum.isForestPoset_orderDual A)⟩

/-! ### The 1-generated free Gödel algebra `FreeGodel1` -/

/-- The 6-element free Gödel algebra on one generator `gen` (`x`), with elements `bot`, `gen`,
`negGen` (`¬x`), `negNegGen` (`¬¬x`), `genOrNegGen` (`x ∨ ¬x`), and `top`. -/
inductive FreeGodel1 : Type
  | bot | gen | negGen | negNegGen | genOrNegGen | top
  deriving DecidableEq

namespace FreeGodel1

/-- Finite enumeration of `FreeGodel1`. -/
instance instFintype : Fintype FreeGodel1 where
  elems := {.bot, .gen, .negGen, .negNegGen, .genOrNegGen, .top}
  complete x := by cases x <;> simp

/-- Decidable order relation `a ≤ b` on `FreeGodel1`. -/
def leFn : FreeGodel1 → FreeGodel1 → Bool
  | .bot, _ | _, .top => true
  | .gen, .gen | .gen, .negNegGen | .gen, .genOrNegGen => true
  | .negGen, .negGen | .negGen, .genOrNegGen => true
  | .negNegGen, .negNegGen | .genOrNegGen, .genOrNegGen => true
  | _, _ => false

/-- Join operation `a ⊔ b` on `FreeGodel1`. -/
def supFn (a b : FreeGodel1) : FreeGodel1 :=
  if leFn a b then b else if leFn b a then a else match a, b with
  | .gen, .negGen | .negGen, .gen => .genOrNegGen
  | _, _ => .top

/-- Meet operation `a ⊓ b` on `FreeGodel1`. -/
def infFn (a b : FreeGodel1) : FreeGodel1 :=
  if leFn a b then a else if leFn b a then b else match a, b with
  | .negNegGen, .genOrNegGen | .genOrNegGen, .negNegGen => .gen
  | _, _ => .bot

/-- Heyting implication `a ⇨ b` on `FreeGodel1`. -/
def himpFn (a b : FreeGodel1) : FreeGodel1 :=
  if leFn a b then .top else match a, b with
  | .top, y => y
  | .gen, .bot | .gen, .negGen | .negNegGen, .bot | .negNegGen, .negGen
  | .genOrNegGen, .negGen => .negGen
  | .negGen, .bot | .negGen, .gen | .negGen, .negNegGen | .genOrNegGen, .gen
  | .genOrNegGen, .negNegGen => .negNegGen
  | .negNegGen, .gen | .negNegGen, .genOrNegGen => .genOrNegGen
  | .genOrNegGen, .bot => .bot
  | _, _ => .top

/-- Partial order instance on `FreeGodel1`. -/
instance instPartialOrder : PartialOrder FreeGodel1 where
  le a b := leFn a b = true
  le_refl a := by revert a; decide
  le_trans a b c := by revert a b c; decide
  le_antisymm a b := by revert a b; decide

/-- Decidability of `≤` on `FreeGodel1`. -/
instance instDecidableLE : DecidableRel (· ≤ · : FreeGodel1 → FreeGodel1 → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (leFn a b = true))

/-- Bounded order instance on `FreeGodel1`. -/
instance instBoundedOrder : BoundedOrder FreeGodel1 where
  top := .top
  bot := .bot
  le_top a := by revert a; decide
  bot_le a := by revert a; decide

/-- Lattice instance on `FreeGodel1`. -/
instance instLattice : Lattice FreeGodel1 where
  sup := supFn
  inf := infFn
  le_sup_left a b := by change leFn a (supFn a b) = true; revert a b; decide
  le_sup_right a b := by change leFn b (supFn a b) = true; revert a b; decide
  sup_le a b c := by
    change leFn a c = true → leFn b c = true → leFn (supFn a b) c = true; revert a b c; decide
  inf_le_left a b := by change leFn (infFn a b) a = true; revert a b; decide
  inf_le_right a b := by change leFn (infFn a b) b = true; revert a b; decide
  le_inf a b c := by
    change leFn a b = true → leFn a c = true → leFn a (infFn b c) = true; revert a b c; decide

/-- Distributive lattice instance on `FreeGodel1`. -/
instance instDistribLattice : DistribLattice FreeGodel1 where
  le_sup_inf a b c := by revert a b c; decide

/-- Heyting algebra instance on `FreeGodel1`. -/
instance instHeytingAlgebra : HeytingAlgebra FreeGodel1 :=
  HeytingAlgebra.ofHImp himpFn fun a b c ↦ by revert a b c; decide

/-- `FreeGodel1` is a Gödel algebra (satisfies prelinearity). -/
instance instIsGodelAlgebra : HeytingAlgebra.IsGodelAlgebra FreeGodel1 where
  prelinear a b := by revert a b; decide

/-- In `FreeGodel1`, `(gen)ᶜ = negGen`. -/
theorem compl_gen : (FreeGodel1.gen)ᶜ = .negGen := rfl

/-- In `FreeGodel1`, `(negGen)ᶜ = negNegGen`. -/
theorem compl_negGen : (FreeGodel1.negGen)ᶜ = .negNegGen := rfl

/-- In `FreeGodel1`, `gen ⊔ negGen = genOrNegGen`. -/
theorem sup_gen_negGen : FreeGodel1.gen ⊔ .negGen = .genOrNegGen := rfl

/-- The generator `gen` is sup-irreducible in `FreeGodel1`. -/
theorem supIrred_gen : SupIrred FreeGodel1.gen :=
  ⟨fun h ↦ absurd (h bot_le) (by decide), fun b c h ↦ by revert b c h; decide⟩

/-- The negated generator `negGen` is sup-irreducible in `FreeGodel1`. -/
theorem supIrred_negGen : SupIrred FreeGodel1.negGen :=
  ⟨fun h ↦ absurd (h bot_le) (by decide), fun b c h ↦ by revert b c h; decide⟩

/-- The doubly negated generator `negNegGen` is sup-irreducible in `FreeGodel1`. -/
theorem supIrred_negNegGen : SupIrred FreeGodel1.negNegGen :=
  ⟨fun h ↦ absurd (h bot_le) (by decide), fun b c h ↦ by revert b c h; decide⟩

/-- The sup-irreducible elements of `FreeGodel1` are precisely `gen`, `negGen`, and
`negNegGen`. -/
theorem supIrred_iff {a : FreeGodel1} :
    SupIrred a ↔ a = .gen ∨ a = .negGen ∨ a = .negNegGen := by
  refine ⟨fun ha ↦ ?_, ?_⟩
  · cases a
    · exact False.elim (not_supIrred_bot ha)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · rcases ha.2 sup_gen_negGen with h | h <;> exact absurd h (by decide)
    · rcases ha.2 (show FreeGodel1.negGen ⊔ .negNegGen = .top by decide) with h | h <;>
        exact absurd h (by decide)
  · rintro (rfl | rfl | rfl); exacts [supIrred_gen, supIrred_negGen, supIrred_negNegGen]

/-- The prime filter `f₁ = ↑gen` in `(HeytingSpectrum FreeGodel1)ᵒᵈ`. -/
def f₁ : (HeytingSpectrum FreeGodel1)ᵒᵈ := OrderDual.toDual
  ⟨Order.PFilter.principal FreeGodel1.gen, Order.PFilter.isPrime_principal_of_supIrred supIrred_gen⟩

/-- The prime filter `f₂ = ↑negGen` in `(HeytingSpectrum FreeGodel1)ᵒᵈ`. -/
def f₂ : (HeytingSpectrum FreeGodel1)ᵒᵈ := OrderDual.toDual
  ⟨Order.PFilter.principal FreeGodel1.negGen,
    Order.PFilter.isPrime_principal_of_supIrred supIrred_negGen⟩

/-- The prime filter `f₃ = ↑negNegGen` in `(HeytingSpectrum FreeGodel1)ᵒᵈ`. -/
def f₃ : (HeytingSpectrum FreeGodel1)ᵒᵈ := OrderDual.toDual
  ⟨Order.PFilter.principal FreeGodel1.negNegGen,
    Order.PFilter.isPrime_principal_of_supIrred supIrred_negNegGen⟩

private lemma spectrum_eq_iff_toPFilter_eq {P Q : (HeytingSpectrum FreeGodel1)ᵒᵈ} :
    P = Q ↔ (OrderDual.ofDual P).toPFilter = (OrderDual.ofDual Q).toPFilter := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ OrderDual.ofDual_inj.mp ?_⟩
  ext a; rw [← HeytingSpectrum.mem_toPFilter_iff, ← HeytingSpectrum.mem_toPFilter_iff, h]

/-- Every prime filter of `FreeGodel1` equals `f₁`, `f₂`, or `f₃`. -/
theorem eq_f₁_or_f₂_or_f₃ (P : (HeytingSpectrum FreeGodel1)ᵒᵈ) : P = f₁ ∨ P = f₂ ∨ P = f₃ := by
  obtain ⟨a, ha, hP⟩ := isPrime_iff_exists_principal_supIrred.mp (OrderDual.ofDual P).isPrime'
  rcases supIrred_iff.mp ha with rfl | rfl | rfl
  · exact Or.inl (spectrum_eq_iff_toPFilter_eq.mpr hP)
  · exact Or.inr (Or.inl (spectrum_eq_iff_toPFilter_eq.mpr hP))
  · exact Or.inr (Or.inr (spectrum_eq_iff_toPFilter_eq.mpr hP))

/-- In the dual spectrum `(HeytingSpectrum FreeGodel1)ᵒᵈ`, `f₁ < f₃`. -/
theorem f₁_lt_f₃ : f₁ < f₃ := lt_of_le_of_ne
  (show f₁ ≤ f₃ from Order.PFilter.principal_le_principal_iff.mpr (by decide))
  fun h ↦ absurd (Order.PFilter.principal_le_principal_iff.mp (show f₃ ≤ f₁ from h.ge)) (by decide)

/-- In `(HeytingSpectrum FreeGodel1)ᵒᵈ`, `¬ f₁ ≤ f₂`. -/
theorem not_f₁_le_f₂ : ¬ f₁ ≤ f₂ := fun h ↦ absurd
  (Order.PFilter.principal_le_principal_iff.mp (show f₁ ≤ f₂ from h)) (by decide)

/-- In `(HeytingSpectrum FreeGodel1)ᵒᵈ`, `¬ f₂ ≤ f₁`. -/
theorem not_f₂_le_f₁ : ¬ f₂ ≤ f₁ := fun h ↦ absurd
  (Order.PFilter.principal_le_principal_iff.mp (show f₂ ≤ f₁ from h)) (by decide)

/-- In `(HeytingSpectrum FreeGodel1)ᵒᵈ`, `¬ f₂ ≤ f₃`. -/
theorem not_f₂_le_f₃ : ¬ f₂ ≤ f₃ := fun h ↦ absurd
  (Order.PFilter.principal_le_principal_iff.mp (show f₂ ≤ f₃ from h)) (by decide)

/-- In `(HeytingSpectrum FreeGodel1)ᵒᵈ`, `¬ f₃ ≤ f₂`. -/
theorem not_f₃_le_f₂ : ¬ f₃ ≤ f₂ := fun h ↦ absurd
  (Order.PFilter.principal_le_principal_iff.mp (show f₃ ≤ f₂ from h)) (by decide)

/-- Distinctness `f₁ ≠ f₂` in `(HeytingSpectrum FreeGodel1)ᵒᵈ`. -/
theorem f₁_ne_f₂ : f₁ ≠ f₂ := fun h ↦ not_f₁_le_f₂ h.le

/-- Distinctness `f₁ ≠ f₃` in `(HeytingSpectrum FreeGodel1)ᵒᵈ`. -/
theorem f₁_ne_f₃ : f₁ ≠ f₃ := f₁_lt_f₃.ne

/-- Distinctness `f₂ ≠ f₃` in `(HeytingSpectrum FreeGodel1)ᵒᵈ`. -/
theorem f₂_ne_f₃ : f₂ ≠ f₃ := fun h ↦ not_f₂_le_f₃ h.le

/-- Equivalence identifying `Fin 3` with `(HeytingSpectrum FreeGodel1)ᵒᵈ`. -/
noncomputable def spectrumDualEquivFin3 : Fin 3 ≃ (HeytingSpectrum FreeGodel1)ᵒᵈ := by
  let f : Fin 3 → (HeytingSpectrum FreeGodel1)ᵒᵈ | 0 => f₁ | 1 => f₂ | 2 => f₃
  refine Equiv.ofBijective f ⟨fun i j hij ↦ ?_, fun P ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [f] at hij
    all_goals first | rfl | exact False.elim (f₁_ne_f₂ hij) | exact False.elim (f₁_ne_f₃ hij) |
      exact False.elim (f₁_ne_f₂ hij.symm) | exact False.elim (f₂_ne_f₃ hij) |
      exact False.elim (f₁_ne_f₃ hij.symm) | exact False.elim (f₂_ne_f₃ hij.symm)
  · rcases eq_f₁_or_f₂_or_f₃ P with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- `Fintype` instance on `HeytingSpectrum FreeGodel1`. -/
noncomputable instance instFintypeSpectrum : Fintype (HeytingSpectrum FreeGodel1) :=
  Fintype.ofEquiv (Fin 3) (spectrumDualEquivFin3.trans OrderDual.ofDual)

/-- The prime spectrum of `FreeGodel1` has cardinality `3`. -/
theorem card_spectrum : Fintype.card (HeytingSpectrum FreeGodel1) = 3 := by
  rw [Fintype.card_congr (spectrumDualEquivFin3.trans OrderDual.ofDual).symm, Fintype.card_fin]

/-- `Fintype` instance on `LowerSet (HeytingSpectrum FreeGodel1)ᵒᵈ`. -/
noncomputable instance instFintypeLowerSetSpectrum :
    Fintype (LowerSet (HeytingSpectrum FreeGodel1)ᵒᵈ) :=
  Fintype.ofEquiv FreeGodel1 (HeytingAlgebra.lowerSetReprOrderIso FreeGodel1).toEquiv

/-- The downset Gödel algebra of `FreeGodel1`'s dual spectrum has cardinality `6`. -/
theorem card_lowerSet_spectrum : Fintype.card (LowerSet (HeytingSpectrum FreeGodel1)ᵒᵈ) = 6 := by
  rw [Fintype.card_congr (HeytingAlgebra.lowerSetReprOrderIso FreeGodel1).toEquiv.symm]; decide

private lemma toLowerSetSpectrum_eq_of_mem_spec {a : FreeGodel1}
    {s : Set (HeytingSpectrum FreeGodel1)ᵒᵈ}
    (h1 : FreeGodel1.gen ≤ a ↔ f₁ ∈ s) (h2 : FreeGodel1.negGen ≤ a ↔ f₂ ∈ s)
    (h3 : FreeGodel1.negNegGen ≤ a ↔ f₃ ∈ s) :
    (HeytingAlgebra.toLowerSetSpectrum a : Set (HeytingSpectrum FreeGodel1)ᵒᵈ) = s := by
  ext P; rw [SetLike.mem_coe, HeytingAlgebra.mem_toLowerSetSpectrum_iff]
  rcases eq_f₁_or_f₂_or_f₃ P with rfl | rfl | rfl
  exacts [Order.PFilter.mem_principal.trans h1,
    Order.PFilter.mem_principal.trans h2, Order.PFilter.mem_principal.trans h3]

/-- Explicit subforest representation of `FreeGodel1.bot` as `∅`. -/
theorem toLowerSetSpectrum_bot :
    (HeytingAlgebra.toLowerSetSpectrum FreeGodel1.bot : Set (HeytingSpectrum FreeGodel1)ᵒᵈ) =
      ∅ := by
  ext P; simp only [SetLike.mem_coe, HeytingAlgebra.mem_toLowerSetSpectrum_iff,
    Set.mem_empty_iff_false, iff_false]; exact (OrderDual.ofDual P).bot_notMem

/-- Explicit subforest representation of `FreeGodel1.gen` as `{f₁}`. -/
theorem toLowerSetSpectrum_gen :
    (HeytingAlgebra.toLowerSetSpectrum FreeGodel1.gen : Set (HeytingSpectrum FreeGodel1)ᵒᵈ) =
      {f₁} :=
  toLowerSetSpectrum_eq_of_mem_spec (by simp only [le_refl, Set.mem_singleton_iff])
    (by simp only [Set.mem_singleton_iff, f₁_ne_f₂.symm, iff_false]; decide)
    (by simp only [Set.mem_singleton_iff, f₁_ne_f₃.symm, iff_false]; decide)

/-- Explicit subforest representation of `FreeGodel1.negGen` as `{f₂}`. -/
theorem toLowerSetSpectrum_negGen :
    (HeytingAlgebra.toLowerSetSpectrum FreeGodel1.negGen : Set (HeytingSpectrum FreeGodel1)ᵒᵈ) =
      {f₂} :=
  toLowerSetSpectrum_eq_of_mem_spec
    (by simp only [Set.mem_singleton_iff, f₁_ne_f₂, iff_false]; decide)
    (by simp only [le_refl, Set.mem_singleton_iff])
    (by simp only [Set.mem_singleton_iff, f₂_ne_f₃.symm, iff_false]; decide)

/-- Explicit subforest representation of `FreeGodel1.negNegGen` as `{f₃, f₁}`. -/
theorem toLowerSetSpectrum_negNegGen :
    (HeytingAlgebra.toLowerSetSpectrum FreeGodel1.negNegGen : Set (HeytingSpectrum FreeGodel1)ᵒᵈ) =
      {f₃, f₁} :=
  toLowerSetSpectrum_eq_of_mem_spec
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true, iff_true]; decide)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      f₂_ne_f₃, f₁_ne_f₂.symm, or_self, iff_false]; decide)
    (by simp only [le_refl, Set.mem_insert_iff, true_or])

/-- Explicit subforest representation of `FreeGodel1.genOrNegGen` as `{f₂, f₁}`. -/
theorem toLowerSetSpectrum_genOrNegGen :
    (HeytingAlgebra.toLowerSetSpectrum FreeGodel1.genOrNegGen :
      Set (HeytingSpectrum FreeGodel1)ᵒᵈ) = {f₂, f₁} :=
  toLowerSetSpectrum_eq_of_mem_spec
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true, iff_true]; decide)
    (by simp only [Set.mem_insert_iff, true_or, iff_true]; decide)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      f₂_ne_f₃.symm, f₁_ne_f₃.symm, or_self, iff_false]; decide)

/-- Explicit subforest representation of `FreeGodel1.top` as `Set.univ = {f₁, f₂, f₃}`. -/
theorem toLowerSetSpectrum_top :
    (HeytingAlgebra.toLowerSetSpectrum FreeGodel1.top : Set (HeytingSpectrum FreeGodel1)ᵒᵈ) =
      Set.univ := by
  ext P; simp only [SetLike.mem_coe, HeytingAlgebra.mem_toLowerSetSpectrum_iff,
    Set.mem_univ, iff_true]; exact (OrderDual.ofDual P).top_mem

/-- The universe `(Set.univ : Set (HeytingSpectrum FreeGodel1)ᵒᵈ)` equals `{f₁, f₂, f₃}`. -/
theorem univ_spectrumDual_eq :
    (Set.univ : Set (HeytingSpectrum FreeGodel1)ᵒᵈ) = {f₁, f₂, f₃} := by
  ext P; simpa using eq_f₁_or_f₂_or_f₃ P

/-- Every subforest of `(HeytingSpectrum FreeGodel1)ᵒᵈ` is one of the 6 sets
`∅, Set.univ, {f₂}, {f₁}, {f₂, f₁}, {f₃, f₁}`. -/
theorem lowerSet_spectrum_sets_eq :
    Set.range (fun s : LowerSet (HeytingSpectrum FreeGodel1)ᵒᵈ ↦
      (s : Set (HeytingSpectrum FreeGodel1)ᵒᵈ)) =
      {∅, Set.univ, {f₂}, {f₁}, {f₂, f₁}, {f₃, f₁}} := by
  ext S
  refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨a, rfl⟩ := HeytingAlgebra.toLowerSetSpectrum_surjective (A := FreeGodel1) s
    cases a <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      toLowerSetSpectrum_bot, toLowerSetSpectrum_gen, toLowerSetSpectrum_negGen,
      toLowerSetSpectrum_negNegGen, toLowerSetSpectrum_genOrNegGen, toLowerSetSpectrum_top]
    all_goals tauto
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨_, toLowerSetSpectrum_bot⟩, ⟨_, toLowerSetSpectrum_top⟩,
      ⟨_, toLowerSetSpectrum_negGen⟩, ⟨_, toLowerSetSpectrum_gen⟩,
      ⟨_, toLowerSetSpectrum_genOrNegGen⟩, ⟨_, toLowerSetSpectrum_negNegGen⟩]

end FreeGodel1

/-! ### Modal preimages, canonical forest frames, and representation -/

/-- For any order filter `f` in a `HeytingModalAlgebra`, `boxPreimage A (f : Set A)` is an
order filter. -/
theorem boxPreimage_isFilter {A : Type*} [HeytingModalAlgebra A] (f : Order.PFilter A) :
    Order.IsPFilter (boxPreimage A (f : Set A)) :=
  (boxPreimageFilter f).isPFilter

/-- For any prime order filter `P` in a `HeytingModalAlgebra`, `diamondPreimage A (P : Set A)`
satisfies the upward-closure and join-primality laws `IsCoFilterLaws`. -/
theorem diamondPreimage_isCoFilterLaws {A : Type*} [HeytingModalAlgebra A]
    (P : Order.PFilter A) [P.IsPrime] :
    IsCoFilterLaws A (diamondPreimage A (P : Set A)) := by
  rw [isCoFilterLaws_iff]
  refine ⟨fun _ _ hxy hx ↦ P.mem_of_le (diamond_mono hxy) hx, fun x y hxy ↦ ?_⟩
  rw [mem_diamondPreimage_iff, diamond_sup] at hxy
  exact Order.PFilter.sup_mem_iff.mp hxy

/-- For any prime order filter `P` in a `HeytingModalAlgebra`, `diamondPreimage A (P : Set A)`
is a co-filter if and only if `diamond ⊤ ∈ P`. -/
theorem diamondPreimage_isCoFilter_iff {A : Type*} [HeytingModalAlgebra A]
    (P : Order.PFilter A) [P.IsPrime] :
    IsCoFilter A (diamondPreimage A (P : Set A)) ↔ diamond (⊤ : A) ∈ P := by
  rw [isCoFilter_iff]
  refine ⟨?_, fun htop ↦ ?_⟩
  · rintro ⟨⟨x, hx⟩, _⟩
    exact P.mem_of_le (diamond_mono (le_top : x ≤ ⊤)) hx
  · have hLaws := isCoFilterLaws_iff.mp (diamondPreimage_isCoFilterLaws P)
    exact ⟨⟨⊤, htop⟩, hLaws.1, hLaws.2⟩

/-- Counterexample showing `diamond ⊤ ∈ P` cannot be omitted in `diamondPreimage_isCoFilter_iff`:
in `Fin 3` with `diamond _ := ⊥`, the prime filter `↑(1 : Fin 3)` has empty `diamondPreimage`. -/
theorem exists_isPrime_not_isCoFilter_diamondPreimage :
    ∃ (A : Type) (_ : HeytingModalAlgebra A) (_ : HeytingAlgebra.IsGodelAlgebra A)
      (_ : Finite A) (P : Order.PFilter A),
      P.IsPrime ∧ ¬ IsCoFilter A (diamondPreimage A (P : Set A)) := by
  let inst : HeytingModalAlgebra (Fin 3) :=
    { toHeytingAlgebra := inferInstance
      box := fun _ ↦ ⊤, diamond := fun _ ↦ ⊥
      box_top := rfl, box_inf := fun _ _ ↦ rfl
      diamond_bot := rfl, diamond_sup := fun _ _ ↦ rfl }
  let P : Order.PFilter (Fin 3) := Order.PFilter.principal (1 : Fin 3)
  have hP : P.IsPrime := Order.PFilter.isPrime_principal_of_supIrred
    ⟨fun h ↦ absurd (h (by decide : (0 : Fin 3) ≤ 1)) (by decide),
      fun b c h ↦ by revert b c h; decide⟩
  refine ⟨Fin 3, inst, inferInstance, inferInstance, P, hP, fun hcof ↦ ?_⟩
  have htop : @HeytingModalAlgebra.diamond (Fin 3) inst (⊤ : Fin 3) ∈ P :=
    (@diamondPreimage_isCoFilter_iff (Fin 3) inst P hP).mp hcof
  exact absurd (Order.PFilter.mem_principal.mp htop) (by decide)

/-- The canonical box relation `canonicalBoxRel A` satisfies monotonicity `(M)` in its first
argument. -/
theorem hasMonoFirst_canonicalBoxRel {A : Type*} [HeytingModalAlgebra A] :
    HasMonoFirst (canonicalBoxRel A) := by
  rw [hasMonoFirst_iff]; intro f g h hfg hfh
  rw [canonicalBoxRel_iff] at hfh ⊢; exact fun a ha ↦ hfh a (hfg ha)

/-- The canonical diamond relation `canonicalDiamondRel A` satisfies antimonotonicity `(A)` in
its first argument. -/
theorem hasAntiFirst_canonicalDiamondRel {A : Type*} [HeytingModalAlgebra A] :
    HasAntiFirst (canonicalDiamondRel A) := by
  rw [hasAntiFirst_iff]; intro f g h hgf hfh
  rw [canonicalDiamondRel_iff] at hfh ⊢; exact fun a ha ↦ hgf (hfh a ha)

/-- For any Gödel algebra with operators `A`, `((HeytingSpectrum A)ᵒᵈ, canonicalBoxRel A,
canonicalDiamondRel A)` is a forest frame. -/
theorem canonicalForestFrame_isForestFrame {A : Type*} [HeytingModalAlgebra A]
    [HeytingAlgebra.IsGodelAlgebra A] :
    IsForestFrame (HeytingSpectrum A)ᵒᵈ (canonicalBoxRel A) (canonicalDiamondRel A) :=
  isForestFrame_iff.mpr ⟨HeytingSpectrum.isForestPoset_orderDual A,
    hasMonoFirst_canonicalBoxRel, hasAntiFirst_canonicalDiamondRel⟩

/-- Canonical complex `HeytingModalAlgebra` on `LowerSet (HeytingSpectrum A)ᵒᵈ` induced by
`canonicalBoxRel A` and `canonicalDiamondRel A`. -/
@[instance_reducible]
def canonicalComplexAlgebra (A : Type*) [HeytingModalAlgebra A] :
    HeytingModalAlgebra (LowerSet (HeytingSpectrum A)ᵒᵈ) :=
  complexHeytingModalAlgebra (hasMonoFirst_canonicalBoxRel (A := A)).hasP1
    (hasAntiFirst_canonicalDiamondRel (A := A)).hasP2

/-- Unfolding of `canonicalComplexAlgebra A`. -/
lemma canonicalComplexAlgebra_def (A : Type*) [HeytingModalAlgebra A] :
    canonicalComplexAlgebra A = complexHeytingModalAlgebra
      (hasMonoFirst_canonicalBoxRel (A := A)).hasP1
      (hasAntiFirst_canonicalDiamondRel (A := A)).hasP2 := rfl

/-- Necessity operator of `canonicalComplexAlgebra A` acts as `lowerBoxOp (canonicalBoxRel A)`. -/
@[simp, grind =]
lemma canonicalComplexAlgebra_box (A : Type*) [HeytingModalAlgebra A]
    (s : LowerSet (HeytingSpectrum A)ᵒᵈ) :
    @HeytingModalAlgebra.box _ (canonicalComplexAlgebra A) s =
      lowerBoxOp (canonicalBoxRel A) (hasMonoFirst_canonicalBoxRel (A := A)).hasP1 s := rfl

/-- Possibility operator of `canonicalComplexAlgebra A` acts as
`lowerDiamondOp (canonicalDiamondRel A)`. -/
@[simp, grind =]
lemma canonicalComplexAlgebra_diamond (A : Type*) [HeytingModalAlgebra A]
    (s : LowerSet (HeytingSpectrum A)ᵒᵈ) :
    @HeytingModalAlgebra.diamond _ (canonicalComplexAlgebra A) s =
      lowerDiamondOp (canonicalDiamondRel A) (hasAntiFirst_canonicalDiamondRel (A := A)).hasP2 s :=
  rfl

/-- For any forest frame `(X, RBox, RDiamond)`, the complex algebra `LowerSet X` is a Gödel
algebra. -/
theorem isGodelAlgebra_complexHeytingModalAlgebra {X : Type*} [PartialOrder X]
    {RBox RDiamond : X → X → Prop} (hF : IsForestFrame X RBox RDiamond) :
    @HeytingAlgebra.IsGodelAlgebra (LowerSet X)
      (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2).toHeytingAlgebra :=
  LowerSet.isGodelAlgebra_iff_isForestPoset.mpr hF.1

/-- For any Gödel algebra with operators `A`, `LowerSet (HeytingSpectrum A)ᵒᵈ` with
`canonicalComplexAlgebra A` is a Gödel algebra. -/
theorem isGodelAlgebra_canonicalComplexAlgebra (A : Type*) [HeytingModalAlgebra A]
    [HeytingAlgebra.IsGodelAlgebra A] :
    @HeytingAlgebra.IsGodelAlgebra (LowerSet (HeytingSpectrum A)ᵒᵈ)
      (canonicalComplexAlgebra A).toHeytingAlgebra :=
  isGodelAlgebra_complexHeytingModalAlgebra canonicalForestFrame_isForestFrame

/-- In any `HeytingModalAlgebra`, `toLowerSetSpectrum` commutes with `box` (without requiring
finiteness or prelinearity). -/
theorem toLowerSetSpectrum_box {A : Type*} [HeytingModalAlgebra A] (a : A) :
    HeytingAlgebra.toLowerSetSpectrum (box a) =
      lowerBoxOp (canonicalBoxRel A) (hasMonoFirst_canonicalBoxRel (A := A)).hasP1
        (HeytingAlgebra.toLowerSetSpectrum a) := by
  ext f; simp only [SetLike.mem_coe, HeytingAlgebra.mem_toLowerSetSpectrum_iff, mem_lowerBoxOp_iff]
  refine ⟨fun hfa g hfg ↦ (canonicalBoxRel_iff.mp hfg) a hfa, fun hbox ↦ ?_⟩
  by_contra hnot
  have ha_notMem : a ∉ boxPreimageFilter (OrderDual.ofDual f).toPFilter := by
    rwa [mem_boxPreimageFilter_iff, HeytingSpectrum.mem_toPFilter_iff]
  obtain ⟨g, hg, hle, hag⟩ := Order.PFilter.exists_isPrime_ge_notMem
    (boxPreimageFilter (OrderDual.ofDual f).toPFilter) ha_notMem
  refine hag (hbox (OrderDual.toDual ⟨g, hg⟩) (canonicalBoxRel_iff.mpr fun x hx ↦ ?_))
  exact hle ((mem_boxPreimageFilter_iff (f := (OrderDual.ofDual f).toPFilter)).mpr hx)

/-- For any element `a` in a `HeytingModalAlgebra`, the image under `diamond` of the principal
filter `↑a` is contained in the principal filter `↑(diamond a)`. -/
theorem claim0_diamond_principal {A : Type*} [HeytingModalAlgebra A] (a : A) :
    (diamond : A → A) '' (Order.PFilter.principal a : Set A) ⊆
      (Order.PFilter.principal (diamond a) : Set A) := by
  rintro _ ⟨b, hb, rfl⟩
  rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hb ⊢; exact diamond_mono hb

/-- If `P ∈ toLowerSetSpectrum (diamond a)`, then the principal filter `↑(diamond a)` is
contained in `P`. -/
theorem claim1_principal_diamond_subset {A : Type*} [HeytingModalAlgebra A] {a : A}
    {P : (HeytingSpectrum A)ᵒᵈ} (hP : P ∈ HeytingAlgebra.toLowerSetSpectrum (diamond a)) :
    (Order.PFilter.principal (diamond a) : Set A) ⊆
      ((OrderDual.ofDual P : HeytingSpectrum A) : Set A) := by
  intro x hx; rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hx
  exact (OrderDual.ofDual P).mem_of_le hx (HeytingAlgebra.mem_toLowerSetSpectrum_iff.mp hP)

/-- In any `HeytingModalAlgebra`, `toLowerSetSpectrum` commutes with `diamond` on every
sup-irreducible element `a`. -/
theorem toLowerSetSpectrum_diamond_of_supIrred {A : Type*} [HeytingModalAlgebra A] {a : A}
    (ha : SupIrred a) :
    HeytingAlgebra.toLowerSetSpectrum (diamond a) =
      lowerDiamondOp (canonicalDiamondRel A) (hasAntiFirst_canonicalDiamondRel (A := A)).hasP2
        (HeytingAlgebra.toLowerSetSpectrum a) := by
  ext P
  simp only [SetLike.mem_coe, HeytingAlgebra.mem_toLowerSetSpectrum_iff, mem_lowerDiamondOp_iff]
  refine ⟨fun hP ↦ ?_, fun ⟨Q, hQa, hPQ⟩ ↦ (canonicalDiamondRel_iff.mp hPQ) a hQa⟩
  refine ⟨OrderDual.toDual ⟨Order.PFilter.principal a,
    Order.PFilter.isPrime_principal_of_supIrred ha⟩, Order.PFilter.mem_principal.mpr le_rfl, ?_⟩
  exact canonicalDiamondRel_iff.mpr fun b hb ↦
    claim1_principal_diamond_subset (a := a) (P := P) hP
      (claim0_diamond_principal a ⟨b, hb, rfl⟩)

private lemma toLowerSetSpectrum_bot {A : Type*} [HeytingAlgebra A] :
    HeytingAlgebra.toLowerSetSpectrum (⊥ : A) = ⊥ := by
  ext P; exact ⟨fun h ↦ (OrderDual.ofDual P).bot_notMem h, False.elim⟩

private lemma toLowerSetSpectrum_sup {A : Type*} [HeytingAlgebra A] (a b : A) :
    HeytingAlgebra.toLowerSetSpectrum (a ⊔ b) =
      HeytingAlgebra.toLowerSetSpectrum a ⊔ HeytingAlgebra.toLowerSetSpectrum b := by
  ext P; exact HeytingSpectrum.sup_mem_iff

/-- In any finite `HeytingModalAlgebra`, `toLowerSetSpectrum` commutes with `diamond`. -/
theorem toLowerSetSpectrum_diamond {A : Type*} [HeytingModalAlgebra A] [Finite A] (a : A) :
    HeytingAlgebra.toLowerSetSpectrum (diamond a) =
      lowerDiamondOp (canonicalDiamondRel A) (hasAntiFirst_canonicalDiamondRel (A := A)).hasP2
        (HeytingAlgebra.toLowerSetSpectrum a) := by
  classical
  obtain ⟨s, rfl, hs⟩ := exists_supIrred_decomposition a
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, diamond_bot, toLowerSetSpectrum_bot, lowerDiamondOp_bot]
  | @insert b s hbn ih =>
    have hs_sub : ∀ c ∈ s, SupIrred c := fun c hc ↦ hs (Finset.mem_insert_of_mem hc)
    rw [Finset.sup_insert, id_eq, diamond_sup, toLowerSetSpectrum_sup, toLowerSetSpectrum_sup,
      lowerDiamondOp_sup, toLowerSetSpectrum_diamond_of_supIrred
        (hs (Finset.mem_insert_self b s)), ih hs_sub]

/-- Jónsson–Tarski representation isomorphism between a finite `HeytingModalAlgebra` (in particular
any finite Gödel algebra with operators) and the canonical subforest complex algebra
`canonicalComplexAlgebra A`. -/
noncomputable def canonReprEquiv (A : Type*) [HeytingModalAlgebra A] [Finite A] :
    @HeytingModalEquiv A (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (canonicalComplexAlgebra A) :=
  let _ := canonicalComplexAlgebra A
  { toRelIso := HeytingAlgebra.lowerSetReprOrderIso A
    map_box' := fun a ↦ toLowerSetSpectrum_box a
    map_diamond' := fun a ↦ toLowerSetSpectrum_diamond a }

/-- Evaluation of `canonReprEquiv A` coincides with `HeytingAlgebra.toLowerSetSpectrum`. -/
@[simp, grind =]
lemma canonReprEquiv_apply {A : Type*} [HeytingModalAlgebra A] [Finite A] (a : A) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (canonicalComplexAlgebra A))) (canonReprEquiv A) a =
      HeytingAlgebra.toLowerSetSpectrum a := rfl

/-- `canonReprEquiv A` commutes with `box`. -/
theorem canonReprEquiv_box {A : Type*} [HeytingModalAlgebra A] [Finite A] (a : A) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (canonicalComplexAlgebra A))) (canonReprEquiv A)
        (box a) =
      @HeytingModalAlgebra.box _ (canonicalComplexAlgebra A) (@DFunLike.coe _ _ _
        (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A
          (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (canonicalComplexAlgebra A)))
        (canonReprEquiv A) a) :=
  let _ := canonicalComplexAlgebra A; HeytingModalHomClass.map_box (canonReprEquiv A) a

/-- `canonReprEquiv A` commutes with `diamond`. -/
theorem canonReprEquiv_diamond {A : Type*} [HeytingModalAlgebra A] [Finite A] (a : A) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (canonicalComplexAlgebra A))) (canonReprEquiv A)
        (diamond a) =
      @HeytingModalAlgebra.diamond _ (canonicalComplexAlgebra A) (@DFunLike.coe _ _ _
        (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A
          (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (canonicalComplexAlgebra A)))
        (canonReprEquiv A) a) :=
  let _ := canonicalComplexAlgebra A; HeytingModalHomClass.map_diamond (canonReprEquiv A) a

section IsoClosed

universe u

/-- Every finite Gödel algebra with operators belonging to an isomorphism-closed subclass `K` has
its canonical subforest representation in `K`. -/
theorem repr_mem_of_isoClosed
    (K : ∀ (B : Type u) [HeytingModalAlgebra B] [HeytingAlgebra.IsGodelAlgebra B], Prop)
    (hK : ∀ {B C : Type u} [HeytingModalAlgebra B] [HeytingAlgebra.IsGodelAlgebra B]
      [HeytingModalAlgebra C] [HeytingAlgebra.IsGodelAlgebra C],
      HeytingModalEquiv B C → K B → K C)
    {A : Type u} [HeytingModalAlgebra A] [HeytingAlgebra.IsGodelAlgebra A] [Finite A]
    (hA : K A) :
    @K (LowerSet (HeytingSpectrum A)ᵒᵈ) (canonicalComplexAlgebra A)
      (isGodelAlgebra_canonicalComplexAlgebra A) :=
  @hK A (LowerSet (HeytingSpectrum A)ᵒᵈ) _ _ (canonicalComplexAlgebra A)
    (isGodelAlgebra_canonicalComplexAlgebra A) (canonReprEquiv A) hA

end IsoClosed

end Papers.arxiv_2110_02528

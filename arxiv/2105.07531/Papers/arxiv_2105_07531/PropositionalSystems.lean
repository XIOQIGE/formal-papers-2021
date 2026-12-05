module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Positivstellensatz
public import Mathlib.Algebra.Ring.IsFormallyReal
public import PaperLib.RingTheory.Ideal.RealNullstellensatz

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.Polynomial.Eval.Infinity

/-!
# Propositional and Algebraic Proof Systems (§§2.1--2.3 of `arXiv:2105.07531`)

This module formalizes Sections 2.1--2.3 (`sec:prop_systems`, lines 573--907 and 1152--1186 of
`BA-SoS-full-version.tex`) of *First-Order Reasoning and Efficient Semi-Algebraic Proofs*
(`arXiv:2105.07531`) by Fedor Part, Neil Thapen, and Iddo Tzameret. All results are proved under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.eqSetMul`, `Papers.arxiv_2105_07531.boolAxiomSet`: product of sets
  of polynomial equations (`def:set_product`) and the Boolean axiom set $\{x_i^2 - x_i\}$.
* `Papers.arxiv_2105_07531.PCRProof`, `Papers.arxiv_2105_07531.PCRadProof`,
  `Papers.arxiv_2105_07531.PCPlusNoRadProof`, `Papers.arxiv_2105_07531.PCPlusProof`,
  `Papers.arxiv_2105_07531.proofDegree`: dynamic polynomial calculus proof systems
  $\mathsf{PC}_{\mathcal{R}}$ (`def:PCR`), $\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$, and
  $\mathsf{PC}^{+}_{\mathcal{R}}$ (`def:pcPR`), together with derivation degree (`def:degree`) and
  set-to-set derivations (`sec:large_derivations`).
* `Papers.arxiv_2105_07531.NullstellensatzDeriv`, `Papers.arxiv_2105_07531.SoSDeriv`,
  `Papers.arxiv_2105_07531.SoSBoolDeriv`: static Nullstellensatz and Sum-of-Squares
  ($\mathsf{SoS}$ and $\mathsf{SoS + Bool}$) derivations and refutations.

## Main results

* `Papers.arxiv_2105_07531.pcrRefutable_list_iff_cslib`,
  `Papers.arxiv_2105_07531.sosRefutable_list_iff_cslib`: bridges to upstream `Cslib` definitions.
* `Papers.arxiv_2105_07531.hilbert_nullstellensatz`: Hilbert's Nullstellensatz recall.
* `Papers.arxiv_2105_07531.pcrad_implicationally_complete`: Proposition `the:alg_closed_complete`
  (implicational completeness of $\mathsf{PC}^{\mathrm{rad}}_{\mathbb{F}}$ over algebraically closed
  fields, for arbitrary assumption sets).
* `Papers.arxiv_2105_07531.pcPlus_implicationally_complete`,
  `Papers.arxiv_2105_07531.pcPlus_real_implicationally_complete`: Proposition `pro:pcP_complete`
  (implicational completeness of $\mathsf{PC}^{+}$ over real closed fields and $\mathbb{R}$).
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial PaperLib

section EquationSets

variable {σ R : Type*} [CommSemiring R]

/-- Product of two sets of polynomial equations (`def:set_product`,
`BA-SoS-full-version.tex:602-608`): $\mathcal{P} \cdot \mathcal{Q} := \{p \cdot q \mid p \in
\mathcal{P},\, q \in \mathcal{Q}\}$. -/
@[expose] def eqSetMul (P Q : Set (MvPolynomial σ R)) : Set (MvPolynomial σ R) :=
  { r | ∃ p ∈ P, ∃ q ∈ Q, r = p * q }

/-- Membership in `eqSetMul P Q` holds iff the polynomial factors as `p * q` with `p ∈ P` and
`q ∈ Q`. -/
theorem mem_eqSetMul_iff {P Q : Set (MvPolynomial σ R)} {r : MvPolynomial σ R} :
    r ∈ eqSetMul P Q ↔ ∃ p ∈ P, ∃ q ∈ Q, r = p * q :=
  Iff.rfl

/-- Set-builder characterization of `eqSetMul P Q`. -/
theorem eqSetMul_eq_setOf (P Q : Set (MvPolynomial σ R)) :
    eqSetMul P Q = { r | ∃ p ∈ P, ∃ q ∈ Q, r = p * q } :=
  rfl

/-- An assignment `x : σ → R` satisfies a set of polynomial equations `S` when every `p ∈ S`
evaluates to `0` at `x`. -/
@[expose] def SatisfiesEqSet (x : σ → R) (S : Set (MvPolynomial σ R)) : Prop :=
  ∀ p ∈ S, eval x p = 0

/-- Pointwise vanishing characterization of `SatisfiesEqSet`. -/
theorem satisfiesEqSet_iff {x : σ → R} {S : Set (MvPolynomial σ R)} :
    SatisfiesEqSet x S ↔ ∀ p ∈ S, eval x p = 0 :=
  Iff.rfl

/-- Definitional equality characterization of `SatisfiesEqSet`. -/
theorem satisfiesEqSet_eq_forall (x : σ → R) (S : Set (MvPolynomial σ R)) :
    SatisfiesEqSet x S = (∀ p ∈ S, eval x p = 0) :=
  rfl

/-- Empty set of equations is trivially satisfied. -/
theorem satisfiesEqSet_empty (x : σ → R) :
    SatisfiesEqSet x (∅ : Set (MvPolynomial σ R)) :=
  fun _ hp ↦ False.elim hp

/-- Union of equation sets is satisfied iff both sets are satisfied. -/
theorem satisfiesEqSet_union_iff {x : σ → R} {S T : Set (MvPolynomial σ R)} :
    SatisfiesEqSet x (S ∪ T) ↔ SatisfiesEqSet x S ∧ SatisfiesEqSet x T :=
  ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
   fun ⟨hS, hT⟩ p hp ↦ hp.elim (hS p) (hT p)⟩

/-- Semantic consequence `S ⊨ q = 0` over `R`: every common zero of `S` in `R^σ` is a zero of
`q`. -/
@[expose] def EntailsEq (S : Set (MvPolynomial σ R)) (q : MvPolynomial σ R) : Prop :=
  ∀ x : σ → R, SatisfiesEqSet x S → eval x q = 0

/-- Evaluating at `x` vanishes on `eqSetMul P Q` whenever `x` satisfies `P`. -/
theorem satisfiesEqSet_eqSetMul_of_left {x : σ → R} {P : Set (MvPolynomial σ R)}
    (hP : SatisfiesEqSet x P) (Q : Set (MvPolynomial σ R)) :
    SatisfiesEqSet x (eqSetMul P Q) := by
  rintro _ ⟨p, hp, q, _, rfl⟩
  rw [map_mul, hP p hp, zero_mul]

/-- Evaluating at `x` vanishes on `eqSetMul P Q` whenever `x` satisfies `Q`. -/
theorem satisfiesEqSet_eqSetMul_of_right {x : σ → R} (P : Set (MvPolynomial σ R))
    {Q : Set (MvPolynomial σ R)} (hQ : SatisfiesEqSet x Q) :
    SatisfiesEqSet x (eqSetMul P Q) := by
  rintro _ ⟨p, _, q, hq, rfl⟩
  rw [map_mul, hQ q hq, mul_zero]

end EquationSets

/-- The set of Boolean axioms $\{x_v^2 - x_v \mid v \in \sigma\}$ over a commutative ring `R`. -/
@[expose] def boolAxiomSet (σ R : Type*) [CommRing R] : Set (MvPolynomial σ R) :=
  { f | ∃ v : σ, f = X v ^ 2 - X v }

/-- Every `x : σ → Bool` read via `Cslib.BitString.bitPoint` satisfies `boolAxiomSet σ R`. -/
theorem satisfiesEqSet_bitPoint_boolAxiomSet {σ R : Type*} [CommRing R] (x : σ → Bool) :
    SatisfiesEqSet (Cslib.BitString.bitPoint x) (boolAxiomSet σ R) := by
  rintro _ ⟨v, rfl⟩
  exact Cslib.Logic.PL.Algebraic.eval_boolAxiom x v

section DynamicSystems

variable {σ R : Type*} [CommRing R]

/-- Maximum total degree of the polynomials appearing in a dynamic derivation (`def:degree`,
`BA-SoS-full-version.tex:732-738`), equal to `0` on the empty derivation. -/
@[expose] def proofDegree (ls : List (MvPolynomial σ R)) : ℕ :=
  (ls.map MvPolynomial.totalDegree).foldr max 0

/-- `proofDegree ls ≤ d` holds iff every polynomial in `ls` has total degree at most `d`. -/
theorem proofDegree_le_iff {ls : List (MvPolynomial σ R)} {d : ℕ} :
    proofDegree ls ≤ d ↔ ∀ p ∈ ls, p.totalDegree ≤ d :=
  Cslib.Logic.PL.PC.degree_le_iff

@[simp]
theorem proofDegree_nil : proofDegree ([] : List (MvPolynomial σ R)) = 0 := by
  unfold proofDegree; rfl

@[simp]
theorem proofDegree_cons (p : MvPolynomial σ R) (ls : List (MvPolynomial σ R)) :
    proofDegree (p :: ls) = max p.totalDegree (proofDegree ls) := by
  unfold proofDegree; rfl

theorem proofDegree_append (ls₁ ls₂ : List (MvPolynomial σ R)) :
    proofDegree (ls₁ ++ ls₂) = max (proofDegree ls₁) (proofDegree ls₂) := by
  induction ls₁ with
  | nil => simp
  | cons p ls₁ ih =>
    simp only [List.cons_append, proofDegree_cons, ih, max_assoc]

/-- Polynomial Calculus ($\mathsf{PC}_{\mathcal{R}}$) derivations from a set of equations `S`
(`def:PCR`, `BA-SoS-full-version.tex:657-687`), listed with newly derived lines at the head. -/
inductive PCRProof (S : Set (MvPolynomial σ R)) : List (MvPolynomial σ R) → Prop
  | nil : PCRProof S []
  | zero {ls} (h : PCRProof S ls) : PCRProof S (0 :: ls)
  | ax {ls p} (h : PCRProof S ls) (hp : p ∈ S) : PCRProof S (p :: ls)
  | add {ls p r} (a b : R) (h : PCRProof S ls) (hp : p ∈ ls) (hr : r ∈ ls) :
      PCRProof S ((C a * p + C b * r) :: ls)
  | mulVar {ls p} (v : σ) (h : PCRProof S ls) (hp : p ∈ ls) :
      PCRProof S ((X v * p) :: ls)

/-- Radical Polynomial Calculus ($\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$) derivations from `S`
(`BA-SoS-full-version.tex:712-716`), extending $\mathsf{PC}_{\mathcal{R}}$ by the radical rule
$p^2 = 0 \vdash p = 0$. -/
inductive PCRadProof (S : Set (MvPolynomial σ R)) : List (MvPolynomial σ R) → Prop
  | nil : PCRadProof S []
  | zero {ls} (h : PCRadProof S ls) : PCRadProof S (0 :: ls)
  | ax {ls p} (h : PCRadProof S ls) (hp : p ∈ S) : PCRadProof S (p :: ls)
  | add {ls p r} (a b : R) (h : PCRadProof S ls) (hp : p ∈ ls) (hr : r ∈ ls) :
      PCRadProof S ((C a * p + C b * r) :: ls)
  | mulVar {ls p} (v : σ) (h : PCRadProof S ls) (hp : p ∈ ls) :
      PCRadProof S ((X v * p) :: ls)
  | rad {ls p} (h : PCRadProof S ls) (hp2 : p ^ 2 ∈ ls) :
      PCRadProof S (p :: ls)

/-- Radical-free fragment of $\mathsf{PC}^{+}_{\mathcal{R}}$ extending $\mathsf{PC}_{\mathcal{R}}$
solely by the sum-of-squares rule $p^2 + \sum_i q_i^2 = 0 \vdash p^2 = 0$ (used in Proposition
`pro:sos_to_pcp`, `BA-SoS-full-version.tex:1034-1037`). -/
inductive PCPlusNoRadProof (S : Set (MvPolynomial σ R)) : List (MvPolynomial σ R) → Prop
  | nil : PCPlusNoRadProof S []
  | zero {ls} (h : PCPlusNoRadProof S ls) : PCPlusNoRadProof S (0 :: ls)
  | ax {ls p} (h : PCPlusNoRadProof S ls) (hp : p ∈ S) : PCPlusNoRadProof S (p :: ls)
  | add {ls p r} (a b : R) (h : PCPlusNoRadProof S ls) (hp : p ∈ ls) (hr : r ∈ ls) :
      PCPlusNoRadProof S ((C a * p + C b * r) :: ls)
  | mulVar {ls p} (v : σ) (h : PCPlusNoRadProof S ls) (hp : p ∈ ls) :
      PCPlusNoRadProof S ((X v * p) :: ls)
  | sos {ls p} (qs : List (MvPolynomial σ R)) (h : PCPlusNoRadProof S ls)
      (hsos : p ^ 2 + (qs.map fun q ↦ q ^ 2).sum ∈ ls) :
      PCPlusNoRadProof S (p ^ 2 :: ls)

/-- Semi-algebraic dynamic proof system $\mathsf{PC}^{+}_{\mathcal{R}}$ (`def:pcPR`,
`BA-SoS-full-version.tex:718-723`), extending $\mathsf{PC}_{\mathcal{R}}$ by both the radical rule
and the sum-of-squares rule $p^2 + \sum_i q_i^2 = 0 \vdash p^2 = 0$. -/
inductive PCPlusProof (S : Set (MvPolynomial σ R)) : List (MvPolynomial σ R) → Prop
  | nil : PCPlusProof S []
  | zero {ls} (h : PCPlusProof S ls) : PCPlusProof S (0 :: ls)
  | ax {ls p} (h : PCPlusProof S ls) (hp : p ∈ S) : PCPlusProof S (p :: ls)
  | add {ls p r} (a b : R) (h : PCPlusProof S ls) (hp : p ∈ ls) (hr : r ∈ ls) :
      PCPlusProof S ((C a * p + C b * r) :: ls)
  | mulVar {ls p} (v : σ) (h : PCPlusProof S ls) (hp : p ∈ ls) :
      PCPlusProof S ((X v * p) :: ls)
  | rad {ls p} (h : PCPlusProof S ls) (hp2 : p ^ 2 ∈ ls) :
      PCPlusProof S (p :: ls)
  | sos {ls p} (qs : List (MvPolynomial σ R)) (h : PCPlusProof S ls)
      (hsos : p ^ 2 + (qs.map fun q ↦ q ^ 2).sum ∈ ls) :
      PCPlusProof S (p ^ 2 :: ls)

/-- Derivability of `q = 0` from `S` in $\mathsf{PC}_{\mathcal{R}}$ within degree `d`. -/
@[expose] def PCRDerivable (S : Set (MvPolynomial σ R)) (q : MvPolynomial σ R) (d : ℕ) : Prop :=
  ∃ ls, PCRProof S ls ∧ q ∈ ls ∧ proofDegree ls ≤ d

/-- Refutability of `S` (`1 = 0`) in $\mathsf{PC}_{\mathcal{R}}$ within degree `d`. -/
@[expose] def PCRRefutable (S : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  PCRDerivable S 1 d

/-- Derivability of `q = 0` from `S` in $\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$ within degree
`d`. -/
@[expose] def PCRadDerivable (S : Set (MvPolynomial σ R)) (q : MvPolynomial σ R) (d : ℕ) : Prop :=
  ∃ ls, PCRadProof S ls ∧ q ∈ ls ∧ proofDegree ls ≤ d

/-- Refutability of `S` in $\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$ within degree `d`. -/
@[expose] def PCRadRefutable (S : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  PCRadDerivable S 1 d

/-- Refutability of `S` in $\mathsf{PC}^{+}_{\mathcal{R}}$ within degree `d` without using the
radical rule. -/
@[expose] def PCPlusNoRadRefutable (S : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∃ ls, PCPlusNoRadProof S ls ∧ 1 ∈ ls ∧ proofDegree ls ≤ d

/-- Derivability of `q = 0` from `S` in $\mathsf{PC}^{+}_{\mathcal{R}}$ within degree `d`. -/
@[expose] def PCPlusDerivable (S : Set (MvPolynomial σ R)) (q : MvPolynomial σ R) (d : ℕ) : Prop :=
  ∃ ls, PCPlusProof S ls ∧ q ∈ ls ∧ proofDegree ls ≤ d

/-- Refutability of `S` in $\mathsf{PC}^{+}_{\mathcal{R}}$ within degree `d`. -/
@[expose] def PCPlusRefutable (S : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  PCPlusDerivable S 1 d

/-- Set-to-set derivability $F \vdash_{\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}, d} G$
(`sec:large_derivations`, `BA-SoS-full-version.tex:1175-1181`). -/
@[expose] def PCRadDerivesSet (F G : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∀ q ∈ G, PCRadDerivable F q d

/-- Set-to-set derivability $F \vdash_{\mathsf{PC}^{+}_{\mathcal{R}}, d} G$
(`sec:large_derivations`, `BA-SoS-full-version.tex:1175-1181`). -/
@[expose] def PCPlusDerivesSet (F G : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∀ q ∈ G, PCPlusDerivable F q d

/-- Every `PCRProof` lifts to a `PCRadProof`. -/
theorem PCRProof.toPCRad {S : Set (MvPolynomial σ R)} {ls : List (MvPolynomial σ R)}
    (h : PCRProof S ls) : PCRadProof S ls := by
  induction h with
  | nil => exact .nil
  | zero _ ih => exact .zero ih
  | ax _ hp ih => exact .ax ih hp
  | add a b _ hp hr ih => exact .add a b ih hp hr
  | mulVar v _ hp ih => exact .mulVar v ih hp

/-- Every `PCRProof` lifts to a `PCPlusNoRadProof`. -/
theorem PCRProof.toPCPlusNoRad {S : Set (MvPolynomial σ R)} {ls : List (MvPolynomial σ R)}
    (h : PCRProof S ls) : PCPlusNoRadProof S ls := by
  induction h with
  | nil => exact .nil
  | zero _ ih => exact .zero ih
  | ax _ hp ih => exact .ax ih hp
  | add a b _ hp hr ih => exact .add a b ih hp hr
  | mulVar v _ hp ih => exact .mulVar v ih hp

/-- Every `PCRadProof` lifts to a `PCPlusProof`. -/
theorem PCRadProof.toPCPlus {S : Set (MvPolynomial σ R)} {ls : List (MvPolynomial σ R)}
    (h : PCRadProof S ls) : PCPlusProof S ls := by
  induction h with
  | nil => exact .nil
  | zero _ ih => exact .zero ih
  | ax _ hp ih => exact .ax ih hp
  | add a b _ hp hr ih => exact .add a b ih hp hr
  | mulVar v _ hp ih => exact .mulVar v ih hp
  | rad _ hp2 ih => exact .rad ih hp2

/-- Every `PCPlusNoRadProof` lifts to a `PCPlusProof`. -/
theorem PCPlusNoRadProof.toPCPlus {S : Set (MvPolynomial σ R)} {ls : List (MvPolynomial σ R)}
    (h : PCPlusNoRadProof S ls) : PCPlusProof S ls := by
  induction h with
  | nil => exact .nil
  | zero _ ih => exact .zero ih
  | ax _ hp ih => exact .ax ih hp
  | add a b _ hp hr ih => exact .add a b ih hp hr
  | mulVar v _ hp ih => exact .mulVar v ih hp
  | sos qs _ hsos ih => exact .sos qs ih hsos

/-- Monotonicity of `PCRProof` in the assumption set. -/
theorem PCRProof.mono {S T : Set (MvPolynomial σ R)} {ls : List (MvPolynomial σ R)}
    (h : PCRProof S ls) (hST : S ⊆ T) : PCRProof T ls := by
  induction h with
  | nil => exact .nil
  | zero _ ih => exact .zero ih
  | ax _ hp ih => exact .ax ih (hST hp)
  | add a b _ hp hr ih => exact .add a b ih hp hr
  | mulVar v _ hp ih => exact .mulVar v ih hp

/-- Monotonicity of `PCRadProof` in the assumption set. -/
theorem PCRadProof.mono {S T : Set (MvPolynomial σ R)} {ls : List (MvPolynomial σ R)}
    (h : PCRadProof S ls) (hST : S ⊆ T) : PCRadProof T ls := by
  induction h with
  | nil => exact .nil
  | zero _ ih => exact .zero ih
  | ax _ hp ih => exact .ax ih (hST hp)
  | add a b _ hp hr ih => exact .add a b ih hp hr
  | mulVar v _ hp ih => exact .mulVar v ih hp
  | rad _ hp2 ih => exact .rad ih hp2

/-- Monotonicity of `PCPlusProof` in the assumption set. -/
theorem PCPlusProof.mono {S T : Set (MvPolynomial σ R)} {ls : List (MvPolynomial σ R)}
    (h : PCPlusProof S ls) (hST : S ⊆ T) : PCPlusProof T ls := by
  induction h with
  | nil => exact .nil
  | zero _ ih => exact .zero ih
  | ax _ hp ih => exact .ax ih (hST hp)
  | add a b _ hp hr ih => exact .add a b ih hp hr
  | mulVar v _ hp ih => exact .mulVar v ih hp
  | rad _ hp2 ih => exact .rad ih hp2
  | sos qs _ hsos ih => exact .sos qs ih hsos

/-- Concatenation of `PCRProof` derivations from the same set `S`. -/
theorem PCRProof.append {S : Set (MvPolynomial σ R)} {ls₁ ls₂ : List (MvPolynomial σ R)}
    (h₁ : PCRProof S ls₁) (h₂ : PCRProof S ls₂) : PCRProof S (ls₁ ++ ls₂) := by
  induction h₁ with
  | nil => exact h₂
  | zero _ ih => exact .zero ih
  | ax _ hp ih => exact .ax ih hp
  | add a b _ hp hr ih =>
    exact .add a b ih (List.mem_append_left _ hp) (List.mem_append_left _ hr)
  | mulVar v _ hp ih => exact .mulVar v ih (List.mem_append_left _ hp)

/-- Concatenation of `PCRadProof` derivations from the same set `S`. -/
theorem PCRadProof.append {S : Set (MvPolynomial σ R)} {ls₁ ls₂ : List (MvPolynomial σ R)}
    (h₁ : PCRadProof S ls₁) (h₂ : PCRadProof S ls₂) : PCRadProof S (ls₁ ++ ls₂) := by
  induction h₁ with
  | nil => exact h₂
  | zero _ ih => exact .zero ih
  | ax _ hp ih => exact .ax ih hp
  | add a b _ hp hr ih =>
    exact .add a b ih (List.mem_append_left _ hp) (List.mem_append_left _ hr)
  | mulVar v _ hp ih => exact .mulVar v ih (List.mem_append_left _ hp)
  | rad _ hp2 ih => exact .rad ih (List.mem_append_left _ hp2)

/-- Concatenation of `PCPlusNoRadProof` derivations from the same set `S`. -/
theorem PCPlusNoRadProof.append {S : Set (MvPolynomial σ R)} {ls₁ ls₂ : List (MvPolynomial σ R)}
    (h₁ : PCPlusNoRadProof S ls₁) (h₂ : PCPlusNoRadProof S ls₂) :
    PCPlusNoRadProof S (ls₁ ++ ls₂) := by
  induction h₁ with
  | nil => exact h₂
  | zero _ ih => exact .zero ih
  | ax _ hp ih => exact .ax ih hp
  | add a b _ hp hr ih =>
    exact .add a b ih (List.mem_append_left _ hp) (List.mem_append_left _ hr)
  | mulVar v _ hp ih => exact .mulVar v ih (List.mem_append_left _ hp)
  | sos qs _ hsos ih => exact .sos qs ih (List.mem_append_left _ hsos)

/-- Concatenation of `PCPlusProof` derivations from the same set `S`. -/
theorem PCPlusProof.append {S : Set (MvPolynomial σ R)} {ls₁ ls₂ : List (MvPolynomial σ R)}
    (h₁ : PCPlusProof S ls₁) (h₂ : PCPlusProof S ls₂) : PCPlusProof S (ls₁ ++ ls₂) := by
  induction h₁ with
  | nil => exact h₂
  | zero _ ih => exact .zero ih
  | ax _ hp ih => exact .ax ih hp
  | add a b _ hp hr ih =>
    exact .add a b ih (List.mem_append_left _ hp) (List.mem_append_left _ hr)
  | mulVar v _ hp ih => exact .mulVar v ih (List.mem_append_left _ hp)
  | rad _ hp2 ih => exact .rad ih (List.mem_append_left _ hp2)
  | sos qs _ hsos ih => exact .sos qs ih (List.mem_append_left _ hsos)

/-- Compactness / finite-assumption property (`sec:large_derivations`,
`BA-SoS-full-version.tex:1154-1156`): a `PCRadProof` from an arbitrary set `S` is equivalently a
`PCRadProof` from a finite subset `S' ⊆ S`. -/
theorem pcradProof_iff_exists_finset {S : Set (MvPolynomial σ R)}
    {ls : List (MvPolynomial σ R)} :
    PCRadProof S ls ↔
      ∃ S' : Finset (MvPolynomial σ R), (↑S' : Set (MvPolynomial σ R)) ⊆ S ∧
        PCRadProof (↑S' : Set (MvPolynomial σ R)) ls := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨S', hsub, h⟩ ↦ h.mono hsub⟩
  induction h with
  | nil => exact ⟨∅, by simp, .nil⟩
  | zero _ ih =>
    obtain ⟨S', hsub, h'⟩ := ih
    exact ⟨S', hsub, .zero h'⟩
  | @ax _ p _ hp ih =>
    obtain ⟨S', hsub, h'⟩ := ih
    refine ⟨insert p S', ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hp hsub
    · exact .ax (h'.mono (Finset.subset_insert p S')) (Finset.mem_insert_self p S')
  | add a b _ hp hr ih =>
    obtain ⟨S', hsub, h'⟩ := ih
    exact ⟨S', hsub, .add a b h' hp hr⟩
  | mulVar v _ hp ih =>
    obtain ⟨S', hsub, h'⟩ := ih
    exact ⟨S', hsub, .mulVar v h' hp⟩
  | rad _ hp2 ih =>
    obtain ⟨S', hsub, h'⟩ := ih
    exact ⟨S', hsub, .rad h' hp2⟩

/-- Bridge between `PCRRefutable` on a finite list of equations and
`Cslib.Logic.PL.PC.RefutableInDegree`. -/
theorem pcrRefutable_list_iff_cslib [Nontrivial R] (F : List (MvPolynomial σ R)) (d : ℕ) :
    PCRRefutable { f | f ∈ F } d ↔ Cslib.Logic.PL.PC.RefutableInDegree F d := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ls, hls, h1, hdeg⟩
    by_cases hF : F = []
    · subst hF
      have hall0 : ∀ {l}, PCRProof { f : MvPolynomial σ R | f ∈ ([] : List (MvPolynomial σ R)) } l →
          ∀ p ∈ l, p = 0 := by
        intro l hl
        induction hl with
        | nil => simp
        | zero _ ih =>
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · rfl
          · exact ih p hp
        | ax _ hp _ => simp at hp
        | add a b _ hp hr ih =>
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · simp [ih _ hp, ih _ hr]
          · exact ih q hq
        | mulVar v _ hp ih =>
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · simp [ih _ hp]
          · exact ih q hq
      exact False.elim (one_ne_zero (hall0 hls 1 h1))
    · have hconv : ∀ {l}, PCRProof { f | f ∈ F } l →
          ∃ l', Cslib.Logic.PL.PC.IsProof F l' ∧
            (∀ p ∈ l, p ≠ 0 → p ∈ l') ∧
            Cslib.Logic.PL.PC.degree l' ≤ proofDegree l := by
        intro l hl
        induction hl with
        | nil => exact ⟨[], .nil, by simp, le_rfl⟩
        | zero _ ih =>
          obtain ⟨l', hl', hmem', hd'⟩ := ih
          refine ⟨l', hl', ?_, hd'.trans (le_max_right _ _)⟩
          intro p hp hp0
          rcases List.mem_cons.mp hp with rfl | hp
          · exact False.elim (hp0 rfl)
          · exact hmem' p hp hp0
        | @ax _ p _ hp ih =>
          obtain ⟨l', hl', hmem', hd'⟩ := ih
          refine ⟨p :: l', hl'.mem hp, ?_, max_le_max le_rfl hd'⟩
          intro q hq hq0
          rcases List.mem_cons.mp hq with rfl | hq
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem' q hq hq0)
        | @add _ p r a b _ hp hr ih =>
          obtain ⟨l', hl', hmem', hd'⟩ := ih
          by_cases hsum0 : C a * p + C b * r = 0
          · refine ⟨l', hl', ?_, hd'.trans (le_max_right _ _)⟩
            intro q hq hq0
            rcases List.mem_cons.mp hq with rfl | hq
            · exact False.elim (hq0 hsum0)
            · exact hmem' q hq hq0
          · by_cases hp0 : p = 0
            · have hr0 : r ≠ 0 := by
                rintro rfl
                simp [hp0] at hsum0
              have hr' := hmem' r hr hr0
              have heq : C a * p + C b * r = C b * r + C 0 * r := by simp [hp0]
              refine ⟨(C a * p + C b * r) :: l', heq ▸ hl'.linear b 0 hr' hr', ?_,
                max_le_max le_rfl hd'⟩
              intro q hq hq0
              rcases List.mem_cons.mp hq with rfl | hq
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hmem' q hq hq0)
            · by_cases hr0 : r = 0
              · have hp' := hmem' p hp hp0
                have heq : C a * p + C b * r = C a * p + C 0 * p := by simp [hr0]
                refine ⟨(C a * p + C b * r) :: l', heq ▸ hl'.linear a 0 hp' hp', ?_,
                  max_le_max le_rfl hd'⟩
                intro q hq hq0
                rcases List.mem_cons.mp hq with rfl | hq
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hmem' q hq hq0)
              · refine ⟨(C a * p + C b * r) :: l',
                  hl'.linear a b (hmem' p hp hp0) (hmem' r hr hr0), ?_, max_le_max le_rfl hd'⟩
                intro q hq hq0
                rcases List.mem_cons.mp hq with rfl | hq
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hmem' q hq hq0)
        | @mulVar _ p v _ hp ih =>
          obtain ⟨l', hl', hmem', hd'⟩ := ih
          by_cases hxp : X v * p = 0
          · refine ⟨l', hl', ?_, hd'.trans (le_max_right _ _)⟩
            intro q hq hq0
            rcases List.mem_cons.mp hq with rfl | hq
            · exact False.elim (hq0 hxp)
            · exact hmem' q hq hq0
          · have hp0 : p ≠ 0 := by
              rintro rfl
              exact hxp (mul_zero _)
            refine ⟨(X v * p) :: l', hl'.mulVar v (hmem' p hp hp0), ?_, max_le_max le_rfl hd'⟩
            intro q hq hq0
            rcases List.mem_cons.mp hq with rfl | hq
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hmem' q hq hq0)
      obtain ⟨l', hl', hmem', hd'⟩ := hconv hls
      exact ⟨l', hl', hmem' 1 h1 one_ne_zero, hd'.trans hdeg⟩
  · rintro ⟨ls, hls, h1, hdeg⟩
    have hback : ∀ {l}, Cslib.Logic.PL.PC.IsProof F l → PCRProof { f | f ∈ F } l := by
      intro l hl
      induction hl with
      | nil => exact .nil
      | mem _ hp ih => exact .ax ih hp
      | linear a b _ hp hq ih => exact .add a b ih hp hq
      | mulVar v _ hp ih => exact .mulVar v ih hp
    exact ⟨ls, hback hls, h1, hdeg⟩

private theorem eval_linear_eq_zero {x : σ → R} {p r : MvPolynomial σ R} (a b : R)
    (hp0 : eval x p = 0) (hr0 : eval x r = 0) :
    eval x (C a * p + C b * r) = 0 := by
  simp [hp0, hr0]

private theorem eval_mulVar_eq_zero {x : σ → R} {p : MvPolynomial σ R} (v : σ)
    (hp0 : eval x p = 0) :
    eval x (X v * p) = 0 := by
  simp [hp0]

/-- Soundness of $\mathsf{PC}_{\mathcal{R}}$ (`BA-SoS-full-version.tex:689-691`). -/
theorem PCRProof.eval_eq_zero {S : Set (MvPolynomial σ R)} {ls : List (MvPolynomial σ R)}
    (h : PCRProof S ls) {x : σ → R} (hx : SatisfiesEqSet x S) :
    ∀ p ∈ ls, eval x p = 0 := by
  induction h with
  | nil => intro _ hm; cases hm
  | zero _ ih => exact List.forall_mem_cons.mpr ⟨map_zero _, ih⟩
  | ax _ hp ih => exact List.forall_mem_cons.mpr ⟨hx _ hp, ih⟩
  | add a b _ hp hr ih =>
    exact List.forall_mem_cons.mpr ⟨eval_linear_eq_zero a b (ih _ hp) (ih _ hr), ih⟩
  | mulVar v _ hp ih =>
    exact List.forall_mem_cons.mpr ⟨eval_mulVar_eq_zero v (ih _ hp), ih⟩

/-- Soundness of $\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$ over an integral domain
(`BA-SoS-full-version.tex:696-697`). -/
theorem PCRadProof.eval_eq_zero [IsDomain R] {S : Set (MvPolynomial σ R)}
    {ls : List (MvPolynomial σ R)} (h : PCRadProof S ls) {x : σ → R} (hx : SatisfiesEqSet x S) :
    ∀ p ∈ ls, eval x p = 0 := by
  induction h with
  | nil => simp
  | zero _ ih => exact List.forall_mem_cons.mpr ⟨by simp, ih⟩
  | ax _ hp ih => exact List.forall_mem_cons.mpr ⟨hx _ hp, ih⟩
  | add a b _ hp hr ih =>
    exact List.forall_mem_cons.mpr ⟨eval_linear_eq_zero a b (ih _ hp) (ih _ hr), ih⟩
  | mulVar v _ hp ih =>
    exact List.forall_mem_cons.mpr ⟨eval_mulVar_eq_zero v (ih _ hp), ih⟩
  | rad _ hp2 ih =>
    exact List.forall_mem_cons.mpr
      ⟨eq_zero_of_pow_eq_zero ((map_pow (eval x) _ 2).symm.trans (ih _ hp2)), ih⟩

/-- Soundness of $\mathsf{PC}^{+}_{\mathcal{R}}$ over any formally real commutative ring
(`BA-SoS-full-version.tex:698-700`). -/
theorem PCPlusProof.eval_eq_zero [IsFormallyReal R] {S : Set (MvPolynomial σ R)}
    {ls : List (MvPolynomial σ R)} (h : PCPlusProof S ls) {x : σ → R}
    (hx : SatisfiesEqSet x S) : ∀ p ∈ ls, eval x p = 0 := by
  induction h with
  | nil => simp
  | zero _ ih =>
    exact List.forall_mem_cons.mpr ⟨map_zero _, ih⟩
  | ax _ hp ih =>
    exact List.forall_mem_cons.mpr ⟨hx _ hp, ih⟩
  | add a b _ hp hr ih =>
    exact List.forall_mem_cons.mpr ⟨by simp [ih _ hp, ih _ hr], ih⟩
  | mulVar v _ hp ih =>
    exact List.forall_mem_cons.mpr ⟨by simp [ih _ hp], ih⟩
  | rad _ hp2 ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    have hsq := ih _ hp2
    rw [map_pow] at hsq
    exact eq_zero_of_pow_eq_zero hsq
  | @sos _ p qs _ hsos ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    have hsum := ih _ hsos
    rw [map_add, map_pow, map_list_sum, List.map_map] at hsum
    have hs_sq : ∀ l : List (MvPolynomial σ R),
        IsSumSq ((l.map ((eval x) ∘ fun q ↦ q ^ 2)).sum) := by
      intro l
      induction l with
      | nil => simp
      | cons q l ihl =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, map_pow]
        rw [sq]
        exact IsSumSq.sq_add (eval x q) ihl
    have hp_sq : IsSumSq ((eval x p) ^ 2) := by
      rw [sq]
      exact IsSumSq.mul_self (eval x p)
    have hp0 := IsFormallyReal.eq_zero_of_add_right hp_sq (hs_sq qs) hsum
    simpa [map_pow] using hp0

/-- Transitivity of `PCRadDerivable`: if every `g ∈ G` is derivable from `F` in degree `≤ d₁`, and
`q` is derivable from `G` in degree `≤ d₂`, then `q` is derivable from `F` in degree
`≤ max d₁ d₂`. -/
theorem pcradDerivable_trans {F G : Set (MvPolynomial σ R)} {q : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (hFG : PCRadDerivesSet F G d₁) (hGq : PCRadDerivable G q d₂) :
    PCRadDerivable F q (max d₁ d₂) := by
  obtain ⟨ls, hls, hq, hdeg⟩ := hGq
  suffices h_ind : ∀ {l}, PCRadProof G l → proofDegree l ≤ d₂ →
      ∃ l', PCRadProof F l' ∧ (∀ p ∈ l, p ∈ l') ∧ proofDegree l' ≤ max d₁ d₂ by
    obtain ⟨l', hl', hsub, hd'⟩ := h_ind hls hdeg
    exact ⟨l', hl', hsub q hq, hd'⟩
  intro l hl hdl
  induction hl with
  | nil => exact ⟨[], .nil, by simp, Nat.zero_le _⟩
  | zero _ ih =>
    rw [proofDegree_cons, max_le_iff] at hdl
    obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
    refine ⟨0 :: l', .zero hl', ?_, max_le (by simp) hd'⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub p hp)
  | @ax _ p _ hp ih =>
    rw [proofDegree_cons, max_le_iff] at hdl
    obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
    obtain ⟨lp, hlp, hp_mem, hdp⟩ := hFG p hp
    refine ⟨lp ++ l', hlp.append hl', ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ hp_mem
      · exact List.mem_append_right _ (hsub r hr)
    · rw [proofDegree_append]
      exact max_le (hdp.trans (le_max_left _ _)) hd'
  | add a b _ hp hr ih =>
    rw [proofDegree_cons, max_le_iff] at hdl
    obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
    refine ⟨_ :: l', .add a b hl' (hsub _ hp) (hsub _ hr), ?_,
      max_le (hdl.1.trans (le_max_right _ _)) hd'⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub s hs)
  | mulVar v _ hp ih =>
    rw [proofDegree_cons, max_le_iff] at hdl
    obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
    refine ⟨_ :: l', .mulVar v hl' (hsub _ hp), ?_,
      max_le (hdl.1.trans (le_max_right _ _)) hd'⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub s hs)
  | rad _ hp2 ih =>
    rw [proofDegree_cons, max_le_iff] at hdl
    obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
    refine ⟨_ :: l', .rad hl' (hsub _ hp2), ?_,
      max_le (hdl.1.trans (le_max_right _ _)) hd'⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub s hs)

/-- Transitivity of `PCPlusDerivable`: if every `g ∈ G` is derivable from `F` in degree `≤ d₁`, and
`q` is derivable from `G` in degree `≤ d₂`, then `q` is derivable from `F` in degree
`≤ max d₁ d₂`. -/
theorem pcPlusDerivable_trans {F G : Set (MvPolynomial σ R)} {q : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (hFG : PCPlusDerivesSet F G d₁) (hGq : PCPlusDerivable G q d₂) :
    PCPlusDerivable F q (max d₁ d₂) := by
  obtain ⟨ls, hls, hq, hdeg⟩ := hGq
  suffices h_ind : ∀ {l}, PCPlusProof G l → proofDegree l ≤ d₂ →
      ∃ l', PCPlusProof F l' ∧ (∀ p ∈ l, p ∈ l') ∧ proofDegree l' ≤ max d₁ d₂ by
    obtain ⟨l', hl', hsub, hd'⟩ := h_ind hls hdeg
    exact ⟨l', hl', hsub q hq, hd'⟩
  intro l hl hdl
  induction hl with
  | nil => exact ⟨[], .nil, by simp, Nat.zero_le _⟩
  | zero _ ih =>
    rw [proofDegree_cons, max_le_iff] at hdl
    obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
    refine ⟨0 :: l', .zero hl', ?_, max_le (by simp) hd'⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub p hp)
  | @ax _ p _ hp ih =>
    rw [proofDegree_cons, max_le_iff] at hdl
    obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
    obtain ⟨lp, hlp, hp_mem, hdp⟩ := hFG p hp
    refine ⟨lp ++ l', hlp.append hl', ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ hp_mem
      · exact List.mem_append_right _ (hsub r hr)
    · rw [proofDegree_append]
      exact max_le (hdp.trans (le_max_left _ _)) hd'
  | add a b _ hp hr ih =>
    rw [proofDegree_cons, max_le_iff] at hdl
    obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
    refine ⟨_ :: l', .add a b hl' (hsub _ hp) (hsub _ hr), ?_,
      max_le (hdl.1.trans (le_max_right _ _)) hd'⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub s hs)
  | mulVar v _ hp ih =>
    rw [proofDegree_cons, max_le_iff] at hdl
    obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
    refine ⟨_ :: l', .mulVar v hl' (hsub _ hp), ?_,
      max_le (hdl.1.trans (le_max_right _ _)) hd'⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub s hs)
  | rad _ hp2 ih =>
    rw [proofDegree_cons, max_le_iff] at hdl
    obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
    refine ⟨_ :: l', .rad hl' (hsub _ hp2), ?_,
      max_le (hdl.1.trans (le_max_right _ _)) hd'⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub s hs)
  | sos qs _ hsos ih =>
    rw [proofDegree_cons, max_le_iff] at hdl
    obtain ⟨l', hl', hsub, hd'⟩ := ih hdl.2
    refine ⟨_ :: l', .sos qs hl' (hsub _ hsos), ?_,
      max_le (hdl.1.trans (le_max_right _ _)) hd'⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub s hs)

end DynamicSystems

section Completeness

variable {σ : Type*}

/-- From `PCRDerivable S p d`, derive `g * p` in `PCR` within degree
`max d (g.totalDegree + p.totalDegree)`. -/
theorem pcrDerivable_mul_left {R : Type*} [CommRing R] {S : Set (MvPolynomial σ R)}
    {p : MvPolynomial σ R} {d : ℕ} (hp : PCRDerivable S p d) (g : MvPolynomial σ R) :
    PCRDerivable S (g * p) (max d (g.totalDegree + p.totalDegree)) := by
  classical
  have hmon : ∀ (m : σ →₀ ℕ) (c : R),
      PCRDerivable S (monomial m c * p) (max d (m.degree + p.totalDegree)) := by
    intro m
    induction m using Finsupp.induction with
    | zero =>
      intro c
      obtain ⟨ls, hls, hpmem, hdeg⟩ := hp
      have heq : monomial 0 c * p = C c * p + C 0 * p := by simp
      refine ⟨(monomial 0 c * p) :: ls, heq ▸ .add c 0 hls hpmem hpmem, List.mem_cons_self, ?_⟩
      rw [proofDegree_cons, max_le_iff]
      refine ⟨?_, hdeg.trans (le_max_left _ _)⟩
      have htd : (C c * p).totalDegree ≤ p.totalDegree :=
        (totalDegree_mul _ _).trans (by simp)
      simpa using htd.trans (le_max_right _ _)
    | @single_add v e m _ he0 ih =>
      intro c
      induction e with
      | zero => exact False.elim (he0 rfl)
      | succ e ihe =>
        by_cases he : e = 0
        · subst he
          obtain ⟨ls, hls, hmem, hdeg⟩ := ih c
          have hm : monomial (Finsupp.single v 1 + m) c * p = X v * (monomial m c * p) := by
            rw [X, ← mul_assoc, monomial_mul_monomial, one_mul]
          refine ⟨(monomial (Finsupp.single v 1 + m) c * p) :: ls,
            hm ▸ .mulVar v hls hmem, List.mem_cons_self, ?_⟩
          rw [proofDegree_cons, max_le_iff]
          refine ⟨?_, hdeg.trans (max_le_max le_rfl ?_)⟩
          · refine (totalDegree_mul _ _).trans ?_
            exact (Nat.add_le_add_right (totalDegree_monomial_le _ _) _).trans (le_max_right _ _)
          · simp only [map_add, Finsupp.degree_single]
            omega
        · obtain ⟨ls, hls, hmem, hdeg⟩ := ihe he
          have hstep : Finsupp.single v (e + 1) + m =
              Finsupp.single v 1 + (Finsupp.single v e + m) := by
            ext w
            by_cases hw : w = v <;> simp [hw]; omega
          have hm : monomial (Finsupp.single v (e + 1) + m) c * p =
              X v * (monomial (Finsupp.single v e + m) c * p) := by
            rw [hstep, X, ← mul_assoc, monomial_mul_monomial, one_mul]
          refine ⟨(monomial (Finsupp.single v (e + 1) + m) c * p) :: ls,
            hm ▸ .mulVar v hls hmem, List.mem_cons_self, ?_⟩
          rw [proofDegree_cons, max_le_iff]
          refine ⟨?_, hdeg.trans (max_le_max le_rfl ?_)⟩
          · refine (totalDegree_mul _ _).trans ?_
            exact (Nat.add_le_add_right (totalDegree_monomial_le _ _) _).trans (le_max_right _ _)
          · simp only [hstep, map_add, Finsupp.degree_single]
            omega
  have hsum : ∀ s : Finset (σ →₀ ℕ), (∀ m ∈ s, m.degree ≤ g.totalDegree) →
      PCRDerivable S ((∑ m ∈ s, monomial m (g.coeff m)) * p)
        (max d (g.totalDegree + p.totalDegree)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      exact ⟨[0], .zero .nil, by simp, by simp⟩
    | insert m s hms ih =>
      intro hle
      have hm_deg : m.degree ≤ g.totalDegree := hle m (Finset.mem_insert_self m s)
      obtain ⟨ls₁, hls₁, hm₁, hd₁⟩ := hmon m (g.coeff m)
      obtain ⟨ls₂, hls₂, hm₂, hd₂⟩ := ih fun m' hm' ↦ hle m' (Finset.mem_insert_of_mem hm')
      let target := (∑ m' ∈ insert m s, monomial m' (g.coeff m')) * p
      have htarget : target =
          C 1 * (monomial m (g.coeff m) * p) +
            C 1 * ((∑ m' ∈ s, monomial m' (g.coeff m')) * p) := by
        dsimp [target]
        rw [Finset.sum_insert hms]
        simp [add_mul]
      refine ⟨target :: (ls₁ ++ ls₂),
        htarget ▸ .add 1 1 (hls₁.append hls₂) (List.mem_append_left _ hm₁)
          (List.mem_append_right _ hm₂),
        List.mem_cons_self, ?_⟩
      rw [proofDegree_cons, proofDegree_append, max_le_iff]
      refine ⟨?_, max_le (hd₁.trans (max_le_max le_rfl (Nat.add_le_add_right hm_deg _))) hd₂⟩
      have hd_t : target.totalDegree ≤ max d (g.totalDegree + p.totalDegree) := by
        rw [htarget, C_1, one_mul, one_mul]
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (proofDegree_le_iff.mp hd₁ _ hm₁).trans
            (max_le_max le_rfl (Nat.add_le_add_right hm_deg _))
        · exact proofDegree_le_iff.mp hd₂ _ hm₂
      exact hd_t
  have hsupp_eq : ∑ m ∈ g.support, monomial m (g.coeff m) = g := support_sum_monomial_coeff g
  have hres := hsum g.support fun m hm ↦ le_totalDegree hm
  rwa [hsupp_eq] at hres

/-- Add two `PCRDerivable` polynomials within the max of their proof degrees. -/
theorem pcrDerivable_add {R : Type*} [CommRing R] {S : Set (MvPolynomial σ R)}
    {p₁ p₂ : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (h₁ : PCRDerivable S p₁ d₁) (h₂ : PCRDerivable S p₂ d₂) :
    PCRDerivable S (p₁ + p₂) (max d₁ d₂) := by
  obtain ⟨ls₁, hls₁, hm₁, hd₁⟩ := h₁
  obtain ⟨ls₂, hls₂, hm₂, hd₂⟩ := h₂
  have heq : p₁ + p₂ = C 1 * p₁ + C 1 * p₂ := by simp
  refine ⟨(p₁ + p₂) :: (ls₁ ++ ls₂),
    heq ▸ .add 1 1 (hls₁.append hls₂) (List.mem_append_left _ hm₁)
      (List.mem_append_right _ hm₂),
    List.mem_cons_self, ?_⟩
  rw [proofDegree_cons, proofDegree_append, max_le_iff]
  refine ⟨(totalDegree_add _ _).trans (max_le ?_ ?_),
    max_le (hd₁.trans (le_max_left _ _)) (hd₂.trans (le_max_right _ _))⟩
  · exact (proofDegree_le_iff.mp hd₁ _ hm₁).trans (le_max_left _ _)
  · exact (proofDegree_le_iff.mp hd₂ _ hm₂).trans (le_max_right _ _)

/-- Subtract two `PCRDerivable` polynomials within the max of their proof degrees. -/
theorem pcrDerivable_sub {R : Type*} [CommRing R] {S : Set (MvPolynomial σ R)}
    {p₁ p₂ : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (h₁ : PCRDerivable S p₁ d₁) (h₂ : PCRDerivable S p₂ d₂) :
    PCRDerivable S (p₁ - p₂) (max d₁ d₂) := by
  obtain ⟨ls₁, hls₁, hm₁, hd₁⟩ := h₁
  obtain ⟨ls₂, hls₂, hm₂, hd₂⟩ := h₂
  have heq : p₁ - p₂ = C 1 * p₁ + C (-1) * p₂ := by simp [sub_eq_add_neg]
  refine ⟨(p₁ - p₂) :: (ls₁ ++ ls₂),
    heq ▸ .add 1 (-1) (hls₁.append hls₂) (List.mem_append_left _ hm₁)
      (List.mem_append_right _ hm₂),
    List.mem_cons_self, ?_⟩
  rw [proofDegree_cons, proofDegree_append, max_le_iff]
  refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_),
    max_le (hd₁.trans (le_max_left _ _)) (hd₂.trans (le_max_right _ _))⟩
  · exact (proofDegree_le_iff.mp hd₁ _ hm₁).trans (le_max_left _ _)
  · exact (proofDegree_le_iff.mp hd₂ _ hm₂).trans (le_max_right _ _)

/-- Every polynomial in `Ideal.span S` is derivable in $\mathsf{PC}_{\mathcal{R}}$ in some finite
degree. -/
theorem pcrDerivable_of_mem_span {R : Type*} [CommRing R] {S : Set (MvPolynomial σ R)}
    {q : MvPolynomial σ R} (hq : q ∈ Ideal.span S) :
    ∃ d, PCRDerivable S q d := by
  induction hq using Submodule.span_induction with
  | mem p hp =>
    exact ⟨p.totalDegree, [p], .ax .nil hp, List.mem_cons_self, by simp⟩
  | zero =>
    exact ⟨0, [0], .zero .nil, List.mem_cons_self, by simp⟩
  | add p₁ p₂ _ _ ih₁ ih₂ =>
    obtain ⟨d₁, h₁⟩ := ih₁
    obtain ⟨d₂, h₂⟩ := ih₂
    exact ⟨max d₁ d₂, pcrDerivable_add h₁ h₂⟩
  | smul r p _ ih =>
    obtain ⟨d, hdp⟩ := ih
    rw [smul_eq_mul]
    exact ⟨_, pcrDerivable_mul_left hdp r⟩

/-- Iterated radical rule: if `q ^ (2 ^ m)` is derivable in `PCRadProof`, so is `q`. -/
private theorem pcradDerivable_of_pow_two_pow {R : Type*} [CommRing R]
    {S : Set (MvPolynomial σ R)} {q : MvPolynomial σ R} :
    ∀ (m d : ℕ), PCRadDerivable S (q ^ (2 ^ m)) d →
      ∃ d', PCRadDerivable S q d' := by
  intro m
  induction m with
  | zero =>
    intro d h
    exact ⟨d, by simpa using h⟩
  | succ m ih =>
    intro d ⟨ls, hls, hmem, hdeg⟩
    have hpow : (q ^ (2 ^ m)) ^ 2 = q ^ (2 ^ (m + 1)) := by ring
    refine ih (max (q ^ (2 ^ m)).totalDegree d) ⟨q ^ (2 ^ m) :: ls,
      .rad hls (hpow ▸ hmem), List.mem_cons_self, ?_⟩
    rw [proofDegree_cons]
    exact max_le_max le_rfl hdeg

/-- Recall of Hilbert's Nullstellensatz (`BA-SoS-full-version.tex:789-790`), directly referencing
`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`. -/
public theorem hilbert_nullstellensatz {F : Type*} [Field F] [IsAlgClosed F] [Finite σ]
    (J : Ideal (MvPolynomial σ F)) :
    MvPolynomial.vanishingIdeal F (MvPolynomial.zeroLocus F J) = J.radical :=
  MvPolynomial.vanishingIdeal_zeroLocus_eq_radical J

/-- **Proposition `the:alg_closed_complete`** (`BA-SoS-full-version.tex:794-796` and
`sec:large_derivations` lines 1162--1171): over an algebraically closed field `F` and finite
variable set `σ`, $\mathsf{PC}^{\mathrm{rad}}_{F}$ is sound and implicationally complete for
arbitrary (finite or infinite) sets of equations. -/
theorem pcrad_implicationally_complete {F : Type*} [Field F] [IsAlgClosed F] [Finite σ]
    (S : Set (MvPolynomial σ F)) (q : MvPolynomial σ F) :
    EntailsEq S q ↔ ∃ d, PCRadDerivable S q d := by
  refine ⟨fun hent ↦ ?_, fun ⟨d, ls, hls, hq, _⟩ x hx ↦ hls.eval_eq_zero hx q hq⟩
  have hvan : q ∈ MvPolynomial.vanishingIdeal F (MvPolynomial.zeroLocus F (Ideal.span S)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [MvPolynomial.zeroLocus_span] at hx
    simpa [MvPolynomial.aeval_def] using
      hent x fun p hp ↦ by simpa [MvPolynomial.aeval_def] using hx p hp
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hvan
  obtain ⟨k, hk⟩ := hvan
  have hk_le : k ≤ 2 ^ k := Nat.le_of_lt k.lt_two_pow_self
  have hpow2 : q ^ (2 ^ k) ∈ Ideal.span S := by
    have heq : q ^ (2 ^ k) = q ^ (2 ^ k - k) * q ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [heq]
    exact (Ideal.span S).mul_mem_left _ hk
  obtain ⟨d, ls, hls, hmem, hdeg⟩ := pcrDerivable_of_mem_span hpow2
  exact pcradDerivable_of_pow_two_pow k d ⟨ls, hls.toPCRad, hmem, hdeg⟩

/-- Helper: every `IsSumSq s` in `MvPolynomial σ R` is a list sum of squares. -/
private theorem exists_list_sum_sq_of_isSumSq {R : Type*} [CommRing R]
    {s : MvPolynomial σ R} (hs : IsSumSq s) :
    ∃ qs : List (MvPolynomial σ R), s = (qs.map fun q ↦ q ^ 2).sum := by
  induction hs with
  | zero => exact ⟨[], by simp⟩
  | sq_add a _ ih =>
    obtain ⟨qs, rfl⟩ := ih
    exact ⟨a :: qs, by simp [sq]⟩

/-- Helper: in `PCPlusProof`, from a derivable line `p`, any polynomial multiple `g * p` is
derivable. -/
private theorem pcPlusDerivable_mul_left {R : Type*} [CommRing R] {S : Set (MvPolynomial σ R)}
    {p : MvPolynomial σ R} {d : ℕ} (hp : PCPlusDerivable S p d) (g : MvPolynomial σ R) :
    ∃ d', PCPlusDerivable S (g * p) d' := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨ls, hls, hm, hd⟩ := hp
    have heq : C c * p = C c * p + C 0 * p := by simp
    exact ⟨max (C c * p).totalDegree d, (C c * p) :: ls, heq ▸ .add c 0 hls hm hm,
      List.mem_cons_self, max_le_max le_rfl hd⟩
  | add g₁ g₂ ih₁ ih₂ =>
    obtain ⟨d₁, ls₁, hls₁, hm₁, hd₁⟩ := ih₁
    obtain ⟨d₂, ls₂, hls₂, hm₂, hd₂⟩ := ih₂
    have heq : (g₁ + g₂) * p = C 1 * (g₁ * p) + C 1 * (g₂ * p) := by simp [add_mul]
    refine ⟨max ((g₁ + g₂) * p).totalDegree (max d₁ d₂), ((g₁ + g₂) * p) :: (ls₁ ++ ls₂),
      heq ▸ .add 1 1 (hls₁.append hls₂) (List.mem_append_left _ hm₁)
        (List.mem_append_right _ hm₂),
      List.mem_cons_self, ?_⟩
    rw [proofDegree_cons, proofDegree_append]
    exact max_le_max le_rfl (max_le_max hd₁ hd₂)
  | mul_X g₁ v ih =>
    obtain ⟨d₁, ls₁, hls₁, hm₁, hd₁⟩ := ih
    have heq : (g₁ * X v) * p = X v * (g₁ * p) := by ring
    exact ⟨max ((g₁ * X v) * p).totalDegree d₁, ((g₁ * X v) * p) :: ls₁,
      heq ▸ .mulVar v hls₁ hm₁, List.mem_cons_self, max_le_max le_rfl hd₁⟩

/-- **Proposition `pro:pcP_complete`** (`BA-SoS-full-version.tex:817-819` and
`sec:large_derivations` lines 1162--1171) over any real closed ordered field `R`:
$\mathsf{PC}^{+}_{R}$ is sound and implicationally complete for arbitrary sets of equations. -/
theorem pcPlus_implicationally_complete {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Finite σ]
    (S : Set (MvPolynomial σ R)) (q : MvPolynomial σ R) :
    EntailsEq S q ↔ ∃ d, PCPlusDerivable S q d := by
  refine ⟨fun hent ↦ ?_, fun ⟨d, ls, hls, hq, _⟩ x hx ↦ hls.eval_eq_zero hx q hq⟩
  have hvan : q ∈ MvPolynomial.vanishingIdeal R (MvPolynomial.zeroLocus R (Ideal.span S)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [MvPolynomial.zeroLocus_span] at hx
    simpa [MvPolynomial.aeval_def] using hent x fun p hp ↦ by
      simpa [MvPolynomial.aeval_def] using hx p hp
  rw [PaperLib.MvPolynomial.vanishingIdeal_zeroLocus_eq_realRadical,
    PaperLib.Ideal.mem_realRadical_iff] at hvan
  obtain ⟨k, s, hs, hmem⟩ := hvan
  obtain ⟨qs, rfl⟩ := exists_list_sum_sq_of_isSumSq hs
  have hpow_sq : (q ^ k) ^ 2 + (qs.map fun r ↦ r ^ 2).sum ∈ Ideal.span S := by
    have heq : (q ^ k) ^ 2 = q ^ (2 * k) := by ring
    rwa [heq]
  obtain ⟨d₀, ls₀, hls₀, hm₀, hd₀⟩ := pcrDerivable_of_mem_span hpow_sq
  have hsos_step : PCPlusDerivable S ((q ^ k) ^ 2) (max ((q ^ k) ^ 2).totalDegree d₀) :=
    ⟨(q ^ k) ^ 2 :: ls₀, .sos qs hls₀.toPCPlusNoRad.toPCPlus hm₀,
      List.mem_cons_self, max_le_max le_rfl hd₀⟩
  have h2k : (q ^ k) ^ 2 = q ^ (2 * k) := by ring
  rw [h2k] at hsos_step
  have hk_le : 2 * k ≤ 2 ^ (2 * k) := Nat.le_of_lt (2 * k).lt_two_pow_self
  obtain ⟨d₁, hd₁⟩ := pcPlusDerivable_mul_left hsos_step (q ^ (2 ^ (2 * k) - 2 * k))
  have hpow2 : q ^ (2 ^ (2 * k) - 2 * k) * q ^ (2 * k) = q ^ (2 ^ (2 * k)) := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  rw [hpow2] at hd₁
  have hrad_iter : ∀ (m : ℕ) {d' : ℕ}, PCPlusDerivable S (q ^ (2 ^ m)) d' →
      ∃ d'', PCPlusDerivable S q d'' := by
    intro m
    induction m with
    | zero =>
      intro d' h
      exact ⟨d', by simpa using h⟩
    | succ m ihm =>
      intro d' ⟨ls, hls, hm, hd⟩
      have hsq : (q ^ (2 ^ m)) ^ 2 = q ^ (2 ^ (m + 1)) := by ring
      exact ihm ⟨q ^ (2 ^ m) :: ls, .rad hls (hsq ▸ hm), List.mem_cons_self,
        max_le_max le_rfl hd⟩
  exact hrad_iter (2 * k) hd₁

/-- `ℝ` is a real closed field (proved via `IsRealClosed.of_linearOrderedField`, polynomial sign at
`±∞`, and the intermediate value theorem). -/
private theorem isRealClosed_real : IsRealClosed ℝ := by
  refine IsRealClosed.of_linearOrderedField
    (fun {x} hx ↦ ⟨Real.sqrt x, (Real.mul_self_sqrt hx).symm⟩)
    (fun {f} hodd ↦ ?_)
  have hpos_deg : 0 < f.natDegree := Odd.pos hodd
  have hlc_ne : f.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hpos_deg)
  have hcont : Continuous fun x : ℝ ↦ f.eval x := by
    simp only [Polynomial.eval_eq_sum]
    exact continuous_finsetSum _ fun c _ ↦ continuous_const.mul (continuous_pow _)
  obtain ⟨B₁, hB₁⟩ := Polynomial.exists_sign_atTop f
  obtain ⟨B₂, hB₂⟩ := Polynomial.exists_sign_atBot f
  let a : ℝ := min B₂ B₁ - 1
  let b : ℝ := max B₂ B₁ + 1
  have hab : a ≤ b := by
    have h1 : min B₂ B₁ ≤ B₂ := min_le_left _ _
    have h2 : B₂ ≤ max B₂ B₁ := le_max_left _ _
    linarith
  have ha_lt : a < B₂ := by
    have h1 : min B₂ B₁ ≤ B₂ := min_le_left _ _
    linarith
  have hb_gt : B₁ < b := by
    have h1 : B₁ ≤ max B₂ B₁ := le_max_right _ _
    linarith
  have hpow_odd : (-1 : ℝ) ^ f.natDegree = -1 := Odd.neg_one_pow hodd
  rcases lt_trichotomy f.leadingCoeff 0 with hlc_neg | hlc_zero | hlc_pos
  · have htop := hB₁ b hb_gt
    rw [sign_neg hlc_neg] at htop
    have hfb : f.eval b < 0 := sign_eq_neg_one_iff.mp htop
    have hbot := hB₂ a ha_lt
    rw [hpow_odd, mul_neg_one, sign_pos (neg_pos.mpr hlc_neg)] at hbot
    have hfa : 0 < f.eval a := sign_eq_one_iff.mp hbot
    have hmem : (0 : ℝ) ∈ Set.Icc (f.eval b) (f.eval a) := ⟨hfb.le, hfa.le⟩
    obtain ⟨r, _, hr⟩ := intermediate_value_Icc' hab hcont.continuousOn hmem
    exact ⟨r, hr⟩
  · exact False.elim (hlc_ne hlc_zero)
  · have htop := hB₁ b hb_gt
    rw [sign_pos hlc_pos] at htop
    have hfb : 0 < f.eval b := sign_eq_one_iff.mp htop
    have hbot := hB₂ a ha_lt
    rw [hpow_odd, mul_neg_one, sign_neg (neg_neg_of_pos hlc_pos)] at hbot
    have hfa : f.eval a < 0 := sign_eq_neg_one_iff.mp hbot
    have hmem : (0 : ℝ) ∈ Set.Icc (f.eval a) (f.eval b) := ⟨hfa.le, hfb.le⟩
    obtain ⟨r, _, hr⟩ := intermediate_value_Icc hab hcont.continuousOn hmem
    exact ⟨r, hr⟩

/-- **Proposition `pro:pcP_complete`** specialized directly to `ℝ`
(`BA-SoS-full-version.tex:817-819`): $\mathsf{PC}^{+}$ over $\mathbb{R}$ is implicationally
complete. -/
theorem pcPlus_real_implicationally_complete [Finite σ]
    (S : Set (MvPolynomial σ ℝ)) (q : MvPolynomial σ ℝ) :
    EntailsEq S q ↔ ∃ d, PCPlusDerivable S q d := by
  have := isRealClosed_real
  exact pcPlus_implicationally_complete S q

end Completeness

section StaticSystems

variable {σ : Type*}

/-- Static Nullstellensatz derivation of `q = 0` from `S` in degree at most `d`
(`BA-SoS-full-version.tex:861-866`). -/
@[expose] def NullstellensatzDeriv {R : Type*} [CommRing R] (S : Set (MvPolynomial σ R))
    (q : MvPolynomial σ R) (d : ℕ) : Prop :=
  ∃ L : List (MvPolynomial σ R × MvPolynomial σ R),
    (∀ p ∈ L, p.2 ∈ S ∧ (p.1 * p.2).totalDegree ≤ d) ∧
    (L.map fun p ↦ p.1 * p.2).sum = q

/-- Static Nullstellensatz refutation (`1 = 0`) of `S` in degree at most `d`. -/
@[expose]
def NullstellensatzRefutable {R : Type*} [CommRing R] (S : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  NullstellensatzDeriv S 1 d

/-- Static Sum-of-Squares ($\mathsf{SoS}$) derivation of `q ≥ 0` from a set of equations `S` over
`ℝ` in degree at most `d` (`BA-SoS-full-version.tex:870-884`, `895-898`). -/
@[expose] def SoSDeriv (S : Set (MvPolynomial σ ℝ)) (q : MvPolynomial σ ℝ) (d : ℕ) : Prop :=
  ∃ (L : List (MvPolynomial σ ℝ × MvPolynomial σ ℝ)) (sq : List (MvPolynomial σ ℝ)),
    (∀ p ∈ L, p.2 ∈ S ∧ (p.1 * p.2).totalDegree ≤ d) ∧
    (∀ s ∈ sq, 2 * s.totalDegree ≤ d) ∧
    (L.map fun p ↦ p.1 * p.2).sum + (sq.map fun s ↦ s ^ 2).sum = q

/-- Sum-of-Squares ($\mathsf{SoS}$) refutation (`-1 ≥ 0`) of `S` in degree at most `d`
(`BA-SoS-full-version.tex:878-879`). -/
@[expose] def SoSRefutable (S : Set (MvPolynomial σ ℝ)) (d : ℕ) : Prop :=
  SoSDeriv S (-1) d

/-- $\mathsf{SoS + Bool}$ derivation of `q ≥ 0` from `S` in degree at most `d`
(`BA-SoS-full-version.tex:881-883`). -/
@[expose] def SoSBoolDeriv (S : Set (MvPolynomial σ ℝ)) (q : MvPolynomial σ ℝ) (d : ℕ) : Prop :=
  SoSDeriv (S ∪ boolAxiomSet σ ℝ) q d

/-- $\mathsf{SoS + Bool}$ refutation of `S` in degree at most `d`. -/
@[expose] def SoSBoolRefutable (S : Set (MvPolynomial σ ℝ)) (d : ℕ) : Prop :=
  SoSRefutable (S ∪ boolAxiomSet σ ℝ) d

/-- `SoSBoolRefutable S d` is equivalent to `SoSRefutable (S ∪ boolAxiomSet σ ℝ) d`. -/
theorem sosBoolRefutable_iff_sosRefutable {S : Set (MvPolynomial σ ℝ)} {d : ℕ} :
    SoSBoolRefutable S d ↔ SoSRefutable (S ∪ boolAxiomSet σ ℝ) d :=
  Iff.rfl

/-- Definitional equality for `SoSBoolRefutable`. -/
theorem sosBoolRefutable_eq_sosRefutable (S : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    SoSBoolRefutable S d = SoSRefutable (S ∪ boolAxiomSet σ ℝ) d :=
  rfl

/-- `SoSRefutable S d` is equivalent to deriving `-1 ≥ 0` via `SoSDeriv S (-1) d`. -/
theorem sosRefutable_iff_sosDeriv {S : Set (MvPolynomial σ ℝ)} {d : ℕ} :
    SoSRefutable S d ↔ SoSDeriv S (-1) d :=
  Iff.rfl

/-- Definitional equality for `SoSRefutable`. -/
theorem sosRefutable_eq_sosDeriv (S : Set (MvPolynomial σ ℝ)) (d : ℕ) :
    SoSRefutable S d = SoSDeriv S (-1) d :=
  rfl

/-- Bridge between `SoSRefutable` on a finite list `F` and
`Cslib.Logic.PL.SOS.RefutableInDegree F d`. -/
theorem sosRefutable_list_iff_cslib (F : List (MvPolynomial σ ℝ)) (d : ℕ) :
    SoSRefutable { f | f ∈ F } d ↔ Cslib.Logic.PL.SOS.RefutableInDegree F d := by
  refine ⟨?_, ?_⟩
  · rintro ⟨L, sq, hL, hsq, heq⟩
    refine Cslib.Logic.PL.SOS.RefutableInDegree.of_list L hL
      (sq.map fun s ↦ ((1 : ℝ), s))
      (List.forall_mem_map.mpr fun _ _ ↦ zero_le_one)
      (List.forall_mem_map.mpr fun s hs ↦ hsq s hs) ?_
    simpa [List.map_map, Function.comp_def] using heq
  · intro hr
    obtain ⟨r⟩ := Cslib.Logic.PL.SOS.refutableInDegree_iff.mp hr
    refine ⟨(List.finRange F.length).map fun i ↦ (r.mult i, F.get i),
      r.squares.map fun p ↦ C (Real.sqrt p.1) * p.2, ?_, ?_, ?_⟩
    · simp only [List.mem_map, List.mem_finRange, true_and]
      rintro _ ⟨i, rfl⟩
      exact ⟨List.get_mem F i, r.totalDegree_mul_le i⟩
    · simp only [List.mem_map]
      rintro _ ⟨p, hp, rfl⟩
      have hdeg_le : (C (Real.sqrt p.1) * p.2).totalDegree ≤ p.2.totalDegree :=
        (totalDegree_mul _ _).trans (by simp)
      exact (Nat.mul_le_mul_left 2 hdeg_le).trans (r.two_mul_totalDegree_le p hp)
    · rw [List.map_map, List.map_map, ← r.eq, Fin.sum_univ_def]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
      simp only [Function.comp_def, mul_pow, ← map_pow, Real.sq_sqrt (r.weight_nonneg p hp)]

/-- Soundness of `SoSDeriv`: at every common zero of `S` in `ℝ^σ`, `eval x q ≥ 0`. -/
theorem SoSDeriv.eval_nonneg {S : Set (MvPolynomial σ ℝ)} {q : MvPolynomial σ ℝ} {d : ℕ}
    (h : SoSDeriv S q d) {x : σ → ℝ} (hx : SatisfiesEqSet x S) :
    0 ≤ eval x q := by
  obtain ⟨L, sq, hL, _, heq⟩ := h
  rw [← heq, map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
  have hL0 : (L.map ((eval x) ∘ fun p ↦ p.1 * p.2)).sum = 0 := by
    refine List.sum_eq_zero (List.forall_mem_map.mpr fun p hp ↦ ?_)
    simp only [Function.comp_apply, map_mul, hx p.2 (hL p hp).1, mul_zero]
  rw [hL0, zero_add]
  refine List.sum_nonneg (List.forall_mem_map.mpr fun s _ ↦ ?_)
  simp only [Function.comp_apply, map_pow]
  exact sq_nonneg _

end StaticSystems

end Papers.arxiv_2105_07531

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

public import Papers.arxiv_2105_07531.InductiveFormulaClass

/-!
# Inductive Formulas and Two-Sorted Model Semantics (§§3.1--3.2 of `arXiv:2105.07531`)

This module continues `FirstOrderLanguage.lean`, formalizing the inductive formula hierarchy
$\Phi_=^{\mathcal{R}}$ (`def:induc-formulas`) and the standard and integral-domain algebra
semantics (`sec:TPC`, lines 1265--1330 of `BA-SoS-full-version.tex`) of *First-Order Reasoning and
Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`) by Fedor Part, Neil Thapen, and Iddo Tzameret.
All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.Formula.IsIndPC`,
  `Papers.arxiv_2105_07531.Formula.NoRingQuantifiers`: the inductive formula class
  $\Phi_=^{\mathcal{R}}$ (`def:induc-formulas`) and its ring-quantifier-free fragment.
* `Papers.arxiv_2105_07531.Assignment`, `Papers.arxiv_2105_07531.SatisfiesAlg`,
  `Papers.arxiv_2105_07531.SatisfiesStd`, `Papers.arxiv_2105_07531.TrueInBackground`:
  two-sorted algebra and standard model semantics.

## Main results

* `Papers.arxiv_2105_07531.satisfiesAlg_psubst`: simultaneous substitution lemma for two-sorted
  algebra models.
* `Papers.arxiv_2105_07531.satisfiesAlg_iff_satisfiesStd_of_isPureIndex`: algebra invariance of
  pure-index formulas under injective `algebraMap`.
-/

public section

namespace Papers.arxiv_2105_07531
/-! ### 4. Standard & Algebra Models and Substitution Semantics -/

/-- Variable assignment mapping free index variables to `ℕ` and free ring variables to `S`. -/
structure Assignment (S : Type*) where
  /-- Values of free index variables. -/
  ind : ℕ → ℕ
  /-- Values of free ring variables. -/
  ring : ℕ → S

namespace Assignment

/-- Default zero assignment (`BA-SoS-full-version.tex:1985-1987`). -/
@[expose] def default (S : Type*) [Zero S] : Assignment S :=
  ⟨fun _ ↦ 0, fun _ ↦ 0⟩

/-- Update free index variable `i ↦ m` (`α[i ↦ m]`). -/
@[expose] def updateInd {S : Type*} (α : Assignment S) (i m : ℕ) : Assignment S :=
  ⟨Function.update α.ind i m, α.ring⟩

/-- Update free ring variable `y ↦ a` (`α[y ↦ a]`). -/
@[expose] def updateRing {S : Type*} (α : Assignment S) (y : ℕ) (a : S) : Assignment S :=
  ⟨α.ind, Function.update α.ring y a⟩

@[simp] theorem updateInd_ind_self {S : Type*} (α : Assignment S) (i m : ℕ) :
    (α.updateInd i m).ind i = m := by simp [updateInd]

@[simp] theorem updateInd_ind_of_ne {S : Type*} (α : Assignment S) {i j : ℕ} (m : ℕ) (h : j ≠ i) :
    (α.updateInd i m).ind j = α.ind j := by simp [updateInd, h]

@[simp] theorem updateInd_ring {S : Type*} (α : Assignment S) (i m : ℕ) :
    (α.updateInd i m).ring = α.ring := rfl

@[simp] theorem updateInd_idem {S : Type*} (α : Assignment S) (i m₁ m₂ : ℕ) :
    (α.updateInd i m₁).updateInd i m₂ = α.updateInd i m₂ := by simp [updateInd]

@[simp] theorem updateRing_ring_self {S : Type*} (α : Assignment S) (y : ℕ) (a : S) :
    (α.updateRing y a).ring y = a := by simp [updateRing]

@[simp] theorem updateRing_ring_of_ne {S : Type*} (α : Assignment S) {y z : ℕ} (a : S)
    (h : z ≠ y) : (α.updateRing y a).ring z = α.ring z := by simp [updateRing, h]

@[simp] theorem updateRing_ind {S : Type*} (α : Assignment S) (y : ℕ) (a : S) :
    (α.updateRing y a).ind = α.ind := rfl

@[simp] theorem updateRing_idem {S : Type*} (α : Assignment S) (y : ℕ) (a₁ a₂ : S) :
    (α.updateRing y a₁).updateRing y a₂ = α.updateRing y a₂ := by simp [updateRing]

end Assignment

/-- Evaluate an `IndTerm` under free-index assignment `α_ind` and bound-index stack `bi`. -/
@[expose] def evalIndTermAt (α_ind : ℕ → ℕ) (bi : List ℕ) : IndTerm → ℕ
  | .fvar i => α_ind i
  | .bvar k => bi[k]?.getD 0
  | .app _ f args => f fun j ↦ evalIndTermAt α_ind bi (args j)

/-- Top-level evaluation of an `IndTerm`. -/
@[expose] def evalIndTerm (α_ind : ℕ → ℕ) (s : IndTerm) : ℕ :=
  evalIndTermAt α_ind [] s

/-- Evaluate a `RingTerm R` in an `R`-algebra `S` with oracle `A`, free assignment `α`, and bound
stacks `bi` and `br`. -/
@[expose] def evalAlgRingAt {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) : RingTerm R → S
  | .fvar y => α.ring y
  | .bvar k => br[k]?.getD 0
  | .oracle s => A (evalIndTermAt α.ind bi s)
  | .app _ f args => algebraMap R S (f fun j ↦ evalIndTermAt α.ind bi (args j))
  | .add t₁ t₂ => evalAlgRingAt A α bi br t₁ + evalAlgRingAt A α bi br t₂
  | .neg t => -evalAlgRingAt A α bi br t
  | .mul t₁ t₂ => evalAlgRingAt A α bi br t₁ * evalAlgRingAt A α bi br t₂
  | .bigSum _ bound body =>
    ∑ m ∈ Finset.range (evalIndTermAt α.ind bi bound),
      evalAlgRingAt A α (m :: bi) br body

/-- Top-level evaluation of a `RingTerm R` in $\langle \mathbb{N}, S, A \rangle$. -/
@[expose] def evalAlgRing {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (t : RingTerm R) : S :=
  evalAlgRingAt A α [] [] t

/-- Satisfaction of a `Formula R` with bound stacks `bi` and `br` in $\langle \mathbb{N}, S,
A \rangle$. -/
@[expose] def SatisfiesAlgAt {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) : Formula R → Prop
  | .eqInd s₁ s₂ => evalIndTermAt α.ind bi s₁ = evalIndTermAt α.ind bi s₂
  | .eqRing t₁ t₂ => evalAlgRingAt A α bi br t₁ = evalAlgRingAt A α bi br t₂
  | .not φ => ¬ SatisfiesAlgAt A α bi br φ
  | .or φ ψ => SatisfiesAlgAt A α bi br φ ∨ SatisfiesAlgAt A α bi br ψ
  | .and φ ψ => SatisfiesAlgAt A α bi br φ ∧ SatisfiesAlgAt A α bi br ψ
  | .forallInd _ body => ∀ m : ℕ, SatisfiesAlgAt A α (m :: bi) br body
  | .existsInd _ body => ∃ m : ℕ, SatisfiesAlgAt A α (m :: bi) br body
  | .forallRing _ body => ∀ a : S, SatisfiesAlgAt A α bi (a :: br) body
  | .existsRing _ body => ∃ a : S, SatisfiesAlgAt A α bi (a :: br) body

/-- Top-level satisfaction of an $\mathcal{L}_=^{\mathcal{R}}$ formula in $\langle \mathbb{N}, S,
A \rangle$. -/
@[expose] def SatisfiesAlg {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (φ : Formula R) : Prop :=
  SatisfiesAlgAt A α [] [] φ

/-- Top-level evaluation of a `RingTerm R` in the standard model
$\langle \mathbb{N}, R, A \rangle$. -/
@[expose]
def evalStdRing {R : Type*} [CommRing R] (A : ℕ → R) (α : Assignment R) (t : RingTerm R) : R :=
  evalAlgRing A α t

/-- Top-level satisfaction in the standard model $\langle \mathbb{N}, R, A \rangle$
(`BA-SoS-full-version.tex:1274-1280`). -/
@[expose]
def SatisfiesStd {R : Type*} [CommRing R] (A : ℕ → R) (α : Assignment R) (φ : Formula R) : Prop :=
  SatisfiesAlg A α φ

/-- Background truth (`BA-SoS-full-version.tex:1280-1283`, `1357-1364`). -/
@[expose] def TrueInBackground {R : Type*} [CommRing R] (φ : Formula R) : Prop :=
  φ.IsLC ∧ φ.isPureIndex = true ∧ φ.freeIndVars = ∅ ∧ φ.freeRingVars = ∅ ∧
    ∀ (A : ℕ → R) (α : Assignment R), SatisfiesStd A α φ


/-- Constructor equation for `Formula.NoRingQuantifiers` on `.eqInd`. -/
theorem Formula.noRingQuantifiers_eqInd {R : Type*} (s₁ s₂ : IndTerm) :
    (Formula.eqInd s₁ s₂ : Formula R).NoRingQuantifiers = True := rfl

/-- Constructor equation for `Formula.NoRingQuantifiers` on `.eqRing`. -/
theorem Formula.noRingQuantifiers_eqRing {R : Type*} (t₁ t₂ : RingTerm R) :
    (Formula.eqRing t₁ t₂).NoRingQuantifiers = True := rfl

/-- Constructor equation for `Formula.NoRingQuantifiers` on `.not`. -/
theorem Formula.noRingQuantifiers_not {R : Type*} (φ : Formula R) :
    (Formula.not φ).NoRingQuantifiers = φ.NoRingQuantifiers := rfl

/-- Constructor equation for `Formula.NoRingQuantifiers` on `.or`. -/
theorem Formula.noRingQuantifiers_or {R : Type*} (φ ψ : Formula R) :
    (Formula.or φ ψ).NoRingQuantifiers = (φ.NoRingQuantifiers ∧ ψ.NoRingQuantifiers) := rfl

/-- Constructor equation for `Formula.NoRingQuantifiers` on `.and`. -/
theorem Formula.noRingQuantifiers_and {R : Type*} (φ ψ : Formula R) :
    (Formula.and φ ψ).NoRingQuantifiers = (φ.NoRingQuantifiers ∧ ψ.NoRingQuantifiers) := rfl

/-- Constructor equation for `Formula.NoRingQuantifiers` on `.forallInd`. -/
theorem Formula.noRingQuantifiers_forallInd {R : Type*} (v : ℕ) (b : Formula R) :
    (Formula.forallInd v b).NoRingQuantifiers = b.NoRingQuantifiers := rfl

/-- Constructor equation for `Formula.NoRingQuantifiers` on `.existsInd`. -/
theorem Formula.noRingQuantifiers_existsInd {R : Type*} (v : ℕ) (b : Formula R) :
    (Formula.existsInd v b).NoRingQuantifiers = b.NoRingQuantifiers := rfl

/-- Constructor equation for `Formula.NoRingQuantifiers` on `.forallRing`. -/
theorem Formula.noRingQuantifiers_forallRing {R : Type*} (y : ℕ) (b : Formula R) :
    (Formula.forallRing y b).NoRingQuantifiers = False := rfl

/-- Constructor equation for `Formula.NoRingQuantifiers` on `.existsRing`. -/
theorem Formula.noRingQuantifiers_existsRing {R : Type*} (y : ℕ) (b : Formula R) :
    (Formula.existsRing y b).NoRingQuantifiers = False := rfl

/-- Structure characterization of `Assignment.updateInd`. -/
theorem Assignment.updateInd_eq_mk {S : Type*} (α : Assignment S) (i m : ℕ) :
    α.updateInd i m = ⟨Function.update α.ind i m, α.ring⟩ := rfl

/-- Structure characterization of `Assignment.updateRing`. -/
theorem Assignment.updateRing_eq_mk {S : Type*} (α : Assignment S) (y : ℕ) (a : S) :
    α.updateRing y a = ⟨α.ind, Function.update α.ring y a⟩ := rfl

/-- Constructor equation for `evalIndTermAt` on `.fvar`. -/
theorem evalIndTermAt_fvar (α_ind : ℕ → ℕ) (bi : List ℕ) (i : ℕ) :
    evalIndTermAt α_ind bi (.fvar i) = α_ind i := rfl

/-- Constructor equation for `evalIndTermAt` on `.bvar`. -/
theorem evalIndTermAt_bvar (α_ind : ℕ → ℕ) (bi : List ℕ) (k : ℕ) :
    evalIndTermAt α_ind bi (.bvar k) = bi[k]?.getD 0 := rfl

/-- Constructor equation for `evalIndTermAt` on `.app`. -/
theorem evalIndTermAt_app (α_ind : ℕ → ℕ) (bi : List ℕ) (a : ℕ)
    (f : (Fin a → ℕ) → ℕ) (args : Fin a → IndTerm) :
    evalIndTermAt α_ind bi (.app a f args) = f fun j ↦ evalIndTermAt α_ind bi (args j) := rfl

/-- Characterization of `evalIndTerm` at empty bound stack `[]`. -/
theorem evalIndTerm_eq_at_nil (α_ind : ℕ → ℕ) (s : IndTerm) :
    evalIndTerm α_ind s = evalIndTermAt α_ind [] s := rfl

/-- Constructor equation for `evalAlgRingAt` on `.fvar`. -/
theorem evalAlgRingAt_fvar {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (y : ℕ) :
    evalAlgRingAt A α bi br (.fvar y : RingTerm R) = α.ring y := rfl

/-- Constructor equation for `evalAlgRingAt` on `.bvar`. -/
theorem evalAlgRingAt_bvar {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (k : ℕ) :
    evalAlgRingAt A α bi br (.bvar k : RingTerm R) = br[k]?.getD 0 := rfl

/-- Constructor equation for `evalAlgRingAt` on `.oracle`. -/
theorem evalAlgRingAt_oracle {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (s : IndTerm) :
    evalAlgRingAt A α bi br (.oracle s : RingTerm R) = A (evalIndTermAt α.ind bi s) := rfl

/-- Constructor equation for `evalAlgRingAt` on `.app`. -/
theorem evalAlgRingAt_app {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S)
    (a : ℕ) (f : (Fin a → ℕ) → R) (args : Fin a → IndTerm) :
    evalAlgRingAt A α bi br (.app a f args) =
      algebraMap R S (f fun j ↦ evalIndTermAt α.ind bi (args j)) := rfl

/-- Constructor equation for `evalAlgRingAt` on `.add`. -/
theorem evalAlgRingAt_add {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (t₁ t₂ : RingTerm R) :
    evalAlgRingAt A α bi br (.add t₁ t₂) =
      evalAlgRingAt A α bi br t₁ + evalAlgRingAt A α bi br t₂ := rfl

/-- Constructor equation for `evalAlgRingAt` on `.neg`. -/
theorem evalAlgRingAt_neg {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (t : RingTerm R) :
    evalAlgRingAt A α bi br (.neg t) = -evalAlgRingAt A α bi br t := rfl

/-- Constructor equation for `evalAlgRingAt` on `.mul`. -/
theorem evalAlgRingAt_mul {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (t₁ t₂ : RingTerm R) :
    evalAlgRingAt A α bi br (.mul t₁ t₂) =
      evalAlgRingAt A α bi br t₁ * evalAlgRingAt A α bi br t₂ := rfl

/-- Constructor equation for `evalAlgRingAt` on `.bigSum`. -/
theorem evalAlgRingAt_bigSum {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S)
    (v : ℕ) (bd : IndTerm) (body : RingTerm R) :
    evalAlgRingAt A α bi br (.bigSum v bd body) =
      ∑ m ∈ Finset.range (evalIndTermAt α.ind bi bd), evalAlgRingAt A α (m :: bi) br body := rfl

/-- Characterization of `evalAlgRing` at empty bound stacks. -/
theorem evalAlgRing_eq_at_nil {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (t : RingTerm R) :
    evalAlgRing A α t = evalAlgRingAt A α [] [] t := rfl

/-- Characterization of `evalStdRing` via `evalAlgRing`. -/
theorem evalStdRing_eq_evalAlgRing {R : Type*} [CommRing R]
    (A : ℕ → R) (α : Assignment R) (t : RingTerm R) :
    evalStdRing A α t = evalAlgRing A α t := rfl

/-- Constructor equation for `SatisfiesAlgAt` on `.eqInd`. -/
theorem satisfiesAlgAt_eqInd {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (s₁ s₂ : IndTerm) :
    SatisfiesAlgAt A α bi br (.eqInd s₁ s₂ : Formula R) =
      (evalIndTermAt α.ind bi s₁ = evalIndTermAt α.ind bi s₂) := rfl

/-- Constructor equation for `SatisfiesAlgAt` on `.eqRing`. -/
theorem satisfiesAlgAt_eqRing {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (t₁ t₂ : RingTerm R) :
    SatisfiesAlgAt A α bi br (.eqRing t₁ t₂) =
      (evalAlgRingAt A α bi br t₁ = evalAlgRingAt A α bi br t₂) := rfl

/-- Constructor equation for `SatisfiesAlgAt` on `.not`. -/
theorem satisfiesAlgAt_not {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (φ : Formula R) :
    SatisfiesAlgAt A α bi br (.not φ) = (¬ SatisfiesAlgAt A α bi br φ) := rfl

/-- Constructor equation for `SatisfiesAlgAt` on `.or`. -/
theorem satisfiesAlgAt_or {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (φ ψ : Formula R) :
    SatisfiesAlgAt A α bi br (.or φ ψ) =
      (SatisfiesAlgAt A α bi br φ ∨ SatisfiesAlgAt A α bi br ψ) := rfl

/-- Constructor equation for `SatisfiesAlgAt` on `.and`. -/
theorem satisfiesAlgAt_and {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (φ ψ : Formula R) :
    SatisfiesAlgAt A α bi br (.and φ ψ) =
      (SatisfiesAlgAt A α bi br φ ∧ SatisfiesAlgAt A α bi br ψ) := rfl

/-- Constructor equation for `SatisfiesAlgAt` on `.forallInd`. -/
theorem satisfiesAlgAt_forallInd {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (v : ℕ) (b : Formula R) :
    SatisfiesAlgAt A α bi br (.forallInd v b) =
      (∀ m : ℕ, SatisfiesAlgAt A α (m :: bi) br b) := rfl

/-- Constructor equation for `SatisfiesAlgAt` on `.existsInd`. -/
theorem satisfiesAlgAt_existsInd {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (v : ℕ) (b : Formula R) :
    SatisfiesAlgAt A α bi br (.existsInd v b) =
      (∃ m : ℕ, SatisfiesAlgAt A α (m :: bi) br b) := rfl

/-- Constructor equation for `SatisfiesAlgAt` on `.forallRing`. -/
theorem satisfiesAlgAt_forallRing {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (y : ℕ) (b : Formula R) :
    SatisfiesAlgAt A α bi br (.forallRing y b) =
      (∀ a : S, SatisfiesAlgAt A α bi (a :: br) b) := rfl

/-- Constructor equation for `SatisfiesAlgAt` on `.existsRing`. -/
theorem satisfiesAlgAt_existsRing {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (y : ℕ) (b : Formula R) :
    SatisfiesAlgAt A α bi br (.existsRing y b) =
      (∃ a : S, SatisfiesAlgAt A α bi (a :: br) b) := rfl

/-- Characterization of `SatisfiesAlg` at empty bound stacks. -/
theorem satisfiesAlg_eq_at_nil {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (φ : Formula R) :
    SatisfiesAlg A α φ = SatisfiesAlgAt A α [] [] φ := rfl

/-- Characterization of `SatisfiesStd` via `SatisfiesAlg`. -/
theorem satisfiesStd_eq_satisfiesAlg {R : Type*} [CommRing R]
    (A : ℕ → R) (α : Assignment R) (φ : Formula R) :
    SatisfiesStd A α φ = SatisfiesAlg A α φ := rfl

theorem evalIndTermAt_openInd (α_ind : ℕ → ℕ) (bi : List ℕ) {u s : IndTerm}
    (hu : u.IsLC) (hs : s.IsLCAt (bi.length + 1)) :
    evalIndTermAt α_ind bi (s.openInd bi.length u) =
      evalIndTermAt α_ind (bi ++ [evalIndTerm α_ind u]) s := by
  have hu_bi : evalIndTermAt α_ind bi u = evalIndTerm α_ind u := by
    have hrec : ∀ {w : IndTerm}, w.IsLC → evalIndTermAt α_ind bi w = evalIndTermAt α_ind [] w := by
      intro w hw
      induction w with
      | fvar _ => rfl
      | bvar k => exact False.elim (Nat.not_lt_zero k hw)
      | app _ _ _ ih => simp [evalIndTermAt, fun j ↦ ih j (hw j)]
    exact hrec hu
  induction s with
  | fvar _ => rfl
  | bvar j =>
    simp only [IndTerm.openInd_bvar]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · simp [hlt.ne, evalIndTermAt, List.getElem?_append_left hlt]
    · simp [evalIndTermAt, hu_bi]
  | app _ _ _ ih =>
    simp [IndTerm.openInd_app, evalIndTermAt, fun j ↦ ih j (hs j)]

theorem evalAlgRingAt_openInd {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) {u : IndTerm} {t : RingTerm R}
    (hu : u.IsLC) (ht : t.IsLCAt (bi.length + 1) br.length) :
    evalAlgRingAt A α bi br (t.openInd bi.length u) =
      evalAlgRingAt A α (bi ++ [evalIndTerm α.ind u]) br t := by
  induction t generalizing bi with
  | fvar _ | bvar _ => rfl
  | oracle s => simp [RingTerm.openInd_oracle, evalAlgRingAt,
    evalIndTermAt_openInd α.ind bi hu ht]
  | app _ _ _ =>
    simp [RingTerm.openInd_app, evalAlgRingAt, fun j ↦ evalIndTermAt_openInd α.ind bi hu (ht j)]
  | add _ _ ih₁ ih₂ => simp [RingTerm.openInd_add, evalAlgRingAt, ih₁ bi ht.1, ih₂ bi ht.2]
  | neg _ ih => simp [RingTerm.openInd_neg, evalAlgRingAt, ih bi ht]
  | mul _ _ ih₁ ih₂ => simp [RingTerm.openInd_mul, evalAlgRingAt, ih₁ bi ht.1, ih₂ bi ht.2]
  | bigSum _ _ _ ih =>
    simp only [RingTerm.openInd_bigSum, evalAlgRingAt, evalIndTermAt_openInd α.ind bi hu ht.1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simpa [List.cons_append] using ih (m :: bi) (by simpa using ht.2)

theorem evalAlgRingAt_openRing {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) {r t : RingTerm R}
    (hr : r.IsLC) (ht : t.IsLCAt bi.length (br.length + 1)) :
    evalAlgRingAt A α bi br (t.openRing br.length r) =
      evalAlgRingAt A α bi (br ++ [evalAlgRing A α r]) t := by
  have hr_at : ∀ bi' : List ℕ, evalAlgRingAt A α bi' br r = evalAlgRing A α r := by
    intro bi'
    have hgen : ∀ (pre_i : List ℕ) {w : RingTerm R},
        w.IsLCAt pre_i.length 0 →
        evalAlgRingAt A α (pre_i ++ bi') br w = evalAlgRingAt A α pre_i [] w := by
      intro pre_i w
      induction w generalizing pre_i with
      | fvar _ => intro _; rfl
      | bvar k => intro hk; exact False.elim (Nat.not_lt_zero k hk)
      | oracle s =>
        intro hs
        have hseq : ∀ {u : IndTerm}, u.IsLCAt pre_i.length →
            evalIndTermAt α.ind (pre_i ++ bi') u = evalIndTermAt α.ind pre_i u := by
          intro u hu
          induction u with
          | fvar _ => rfl
          | bvar j => simp [evalIndTermAt, List.getElem?_append_left hu]
          | app _ _ _ ihu => simp [evalIndTermAt, fun j ↦ ihu j (hu j)]
        simp [evalAlgRingAt, hseq hs]
      | app _ _ args =>
        intro hs
        have hseq : ∀ {u : IndTerm}, u.IsLCAt pre_i.length →
            evalIndTermAt α.ind (pre_i ++ bi') u = evalIndTermAt α.ind pre_i u := by
          intro u hu
          induction u with
          | fvar _ => rfl
          | bvar j => simp [evalIndTermAt, List.getElem?_append_left hu]
          | app _ _ _ ihu => simp [evalIndTermAt, fun j ↦ ihu j (hu j)]
        simp [evalAlgRingAt, fun j ↦ hseq (hs j)]
      | add _ _ ih₁ ih₂ => intro h; simp [evalAlgRingAt, ih₁ pre_i h.1, ih₂ pre_i h.2]
      | neg _ ih => intro h; simp [evalAlgRingAt, ih pre_i h]
      | mul _ _ ih₁ ih₂ => intro h; simp [evalAlgRingAt, ih₁ pre_i h.1, ih₂ pre_i h.2]
      | bigSum _ bound _ ih =>
        intro ⟨hb, hbody⟩
        have hseq : ∀ {u : IndTerm}, u.IsLCAt pre_i.length →
            evalIndTermAt α.ind (pre_i ++ bi') u = evalIndTermAt α.ind pre_i u := by
          intro u hu
          induction u with
          | fvar _ => rfl
          | bvar j => simp [evalIndTermAt, List.getElem?_append_left hu]
          | app _ _ _ ihu => simp [evalIndTermAt, fun j ↦ ihu j (hu j)]
        simp only [evalAlgRingAt, hseq hb]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simpa [List.cons_append] using ih (m :: pre_i) (by simpa [RingTerm.isLCAt_fvar,
          RingTerm.isLCAt_bvar, RingTerm.isLCAt_oracle, RingTerm.isLCAt_app, RingTerm.isLCAt_add,
          RingTerm.isLCAt_neg, RingTerm.isLCAt_mul, RingTerm.isLCAt_bigSum] using hbody)
    simpa [evalAlgRing] using hgen [] hr
  induction t generalizing bi with
  | fvar _ => rfl
  | bvar j =>
    simp only [RingTerm.openRing_bvar]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · simp [hlt.ne, evalAlgRingAt, List.getElem?_append_left hlt]
    · simp [evalAlgRingAt, hr_at bi]
  | oracle _ | app _ _ _ => rfl
  | add _ _ ih₁ ih₂ => simp [RingTerm.openRing_add, evalAlgRingAt, ih₁ bi ht.1, ih₂ bi ht.2]
  | neg _ ih => simp [RingTerm.openRing_neg, evalAlgRingAt, ih bi ht]
  | mul _ _ ih₁ ih₂ => simp [RingTerm.openRing_mul, evalAlgRingAt, ih₁ bi ht.1, ih₂ bi ht.2]
  | bigSum _ _ _ ih =>
    simp only [RingTerm.openRing_bigSum, evalAlgRingAt]
    exact Finset.sum_congr rfl fun m _ ↦ ih (m :: bi) (by simpa using ht.2)

theorem satisfiesAlgAt_openInd {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) {u : IndTerm} {φ : Formula R}
    (hu : u.IsLC) (hφ : φ.IsLCAt (bi.length + 1) br.length) :
    SatisfiesAlgAt A α bi br (φ.openInd bi.length u) ↔
      SatisfiesAlgAt A α (bi ++ [evalIndTerm α.ind u]) br φ := by
  induction φ generalizing bi br with
  | eqInd s₁ s₂ =>
    simp [Formula.openInd_eqInd, SatisfiesAlgAt, evalIndTermAt_openInd α.ind bi hu hφ.1,
      evalIndTermAt_openInd α.ind bi hu hφ.2]
  | eqRing t₁ t₂ =>
    simp [Formula.openInd_eqRing, SatisfiesAlgAt, evalAlgRingAt_openInd A α bi br hu hφ.1,
      evalAlgRingAt_openInd A α bi br hu hφ.2]
  | not _ ih => simp [Formula.openInd_not, SatisfiesAlgAt, ih bi br hφ]
  | or _ _ ih₁ ih₂ => simp [Formula.openInd_or, SatisfiesAlgAt, ih₁ bi br hφ.1, ih₂ bi br hφ.2]
  | and _ _ ih₁ ih₂ => simp [Formula.openInd_and, SatisfiesAlgAt, ih₁ bi br hφ.1,
    ih₂ bi br hφ.2]
  | forallInd _ _ ih =>
    simp only [Formula.openInd_forallInd, SatisfiesAlgAt]
    exact forall_congr' fun m ↦ by
      simpa [List.cons_append] using ih (m :: bi) br (by simpa [Formula.isLCAt_eqInd,
        Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
        Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
        Formula.isLCAt_existsRing] using hφ)
  | existsInd _ _ ih =>
    simp only [Formula.openInd_existsInd, SatisfiesAlgAt]
    exact exists_congr fun m ↦ by
      simpa [List.cons_append] using ih (m :: bi) br (by simpa [Formula.isLCAt_eqInd,
        Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
        Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
        Formula.isLCAt_existsRing] using hφ)
  | forallRing _ _ ih =>
    simp only [Formula.openInd_forallRing, SatisfiesAlgAt]
    exact forall_congr' fun a ↦ ih bi (a :: br) (by simpa [Formula.isLCAt_eqInd,
      Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
      Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
      Formula.isLCAt_existsRing] using hφ)
  | existsRing _ _ ih =>
    simp only [Formula.openInd_existsRing, SatisfiesAlgAt]
    exact exists_congr fun a ↦ ih bi (a :: br) (by simpa [Formula.isLCAt_eqInd,
      Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
      Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
      Formula.isLCAt_existsRing] using hφ)

theorem satisfiesAlgAt_openRing {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) {r : RingTerm R} {φ : Formula R}
    (hr : r.IsLC) (hφ : φ.IsLCAt bi.length (br.length + 1)) :
    SatisfiesAlgAt A α bi br (φ.openRing br.length r) ↔
      SatisfiesAlgAt A α bi (br ++ [evalAlgRing A α r]) φ := by
  induction φ generalizing bi br with
  | eqInd _ _ => rfl
  | eqRing t₁ t₂ =>
    simp [Formula.openRing_eqRing, SatisfiesAlgAt, evalAlgRingAt_openRing A α bi br hr hφ.1,
      evalAlgRingAt_openRing A α bi br hr hφ.2]
  | not _ ih => simp [Formula.openRing_not, SatisfiesAlgAt, ih bi br hφ]
  | or _ _ ih₁ ih₂ => simp [Formula.openRing_or, SatisfiesAlgAt, ih₁ bi br hφ.1, ih₂ bi br hφ.2]
  | and _ _ ih₁ ih₂ => simp [Formula.openRing_and, SatisfiesAlgAt, ih₁ bi br hφ.1,
    ih₂ bi br hφ.2]
  | forallInd _ _ ih =>
    simp only [Formula.openRing_forallInd, SatisfiesAlgAt]
    exact forall_congr' fun m ↦ ih (m :: bi) br (by simpa [Formula.isLCAt_eqInd,
      Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
      Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
      Formula.isLCAt_existsRing] using hφ)
  | existsInd _ _ ih =>
    simp only [Formula.openRing_existsInd, SatisfiesAlgAt]
    exact exists_congr fun m ↦ ih (m :: bi) br (by simpa [Formula.isLCAt_eqInd,
      Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
      Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
      Formula.isLCAt_existsRing] using hφ)
  | forallRing _ _ ih =>
    simp only [Formula.openRing_forallRing, SatisfiesAlgAt]
    exact forall_congr' fun a ↦
      by simpa [List.cons_append] using ih bi (a :: br) (by simpa [Formula.isLCAt_eqInd,
        Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
        Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
        Formula.isLCAt_existsRing] using hφ)
  | existsRing _ _ ih =>
    simp only [Formula.openRing_existsRing, SatisfiesAlgAt]
    exact exists_congr fun a ↦
      by simpa [List.cons_append] using ih bi (a :: br) (by simpa [Formula.isLCAt_eqInd,
        Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
        Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
        Formula.isLCAt_existsRing] using hφ)

theorem satisfiesAlgAt_closeInd {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (i m : ℕ) {φ : Formula R}
    (hφ : φ.IsLCAt bi.length br.length) :
    SatisfiesAlgAt A α (bi ++ [m]) br (φ.closeInd bi.length i) ↔
      SatisfiesAlgAt A (α.updateInd i m) bi br φ := by
  have hind : ∀ (bi' : List ℕ) {s : IndTerm}, s.IsLCAt bi'.length →
      evalIndTermAt α.ind (bi' ++ [m]) (s.closeInd bi'.length i) =
        evalIndTermAt (α.updateInd i m).ind bi' s := by
    intro bi' s hs
    induction s with
    | fvar j =>
      by_cases hji : j =
        i <;> simp [IndTerm.closeInd_fvar, evalIndTermAt, hji]
    | bvar k =>
      simp [IndTerm.closeInd_bvar, evalIndTermAt, List.getElem?_append_left hs]
    | app _ _ _ ih =>
      simp [IndTerm.closeInd_app, evalIndTermAt, fun j ↦ ih j (hs j)]
  have hrt : ∀ (bi' : List ℕ) (br' : List S) {t : RingTerm R},
      t.IsLCAt bi'.length br'.length →
      evalAlgRingAt A α (bi' ++ [m]) br' (t.closeInd bi'.length i) =
        evalAlgRingAt A (α.updateInd i m) bi' br' t := by
    intro bi' br' t ht
    induction t generalizing bi' with
    | fvar _ | bvar _ => rfl
    | oracle s => simp [RingTerm.closeInd_oracle, evalAlgRingAt, hind bi' ht]
    | app _ _ _ => simp [RingTerm.closeInd_app, evalAlgRingAt, fun j ↦ hind bi' (ht j)]
    | add _ _ ih₁ ih₂ => simp [RingTerm.closeInd_add, evalAlgRingAt, ih₁ bi' ht.1, ih₂ bi' ht.2]
    | neg _ ih => simp [RingTerm.closeInd_neg, evalAlgRingAt, ih bi' ht]
    | mul _ _ ih₁ ih₂ => simp [RingTerm.closeInd_mul, evalAlgRingAt, ih₁ bi' ht.1, ih₂ bi' ht.2]
    | bigSum _ _ _ ih =>
      simp only [RingTerm.closeInd_bigSum, evalAlgRingAt, hind bi' ht.1]
      exact Finset.sum_congr rfl fun n₀ _ ↦ by
        simpa [List.cons_append] using ih (n₀ :: bi') (by simpa using ht.2)
  induction φ generalizing bi br with
  | eqInd _ _ => simp [Formula.closeInd_eqInd, SatisfiesAlgAt, hind bi hφ.1, hind bi hφ.2]
  | eqRing _ _ => simp [Formula.closeInd_eqRing, SatisfiesAlgAt, hrt bi br hφ.1, hrt bi br hφ.2]
  | not _ ih => simp [Formula.closeInd_not, SatisfiesAlgAt, ih bi br hφ]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.closeInd_or, Formula.closeInd_and, SatisfiesAlgAt, ih₁ bi br hφ.1,
      ih₂ bi br hφ.2]
  | forallInd _ _ ih =>
    exact forall_congr' fun n₀ ↦ by
      simpa [List.cons_append] using ih (n₀ :: bi) br (by simpa [Formula.isLCAt_eqInd,
        Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
        Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
        Formula.isLCAt_existsRing] using hφ)
  | existsInd _ _ ih =>
    exact exists_congr fun n₀ ↦ by
      simpa [List.cons_append] using ih (n₀ :: bi) br (by simpa [Formula.isLCAt_eqInd,
        Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
        Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
        Formula.isLCAt_existsRing] using hφ)
  | forallRing _ _ ih =>
    exact forall_congr' fun a ↦ ih bi (a :: br) (by simpa [Formula.isLCAt_eqInd,
      Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
      Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
      Formula.isLCAt_existsRing] using hφ)
  | existsRing _ _ ih =>
    exact exists_congr fun a ↦ ih bi (a :: br) (by simpa [Formula.isLCAt_eqInd,
      Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
      Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
      Formula.isLCAt_existsRing] using hφ)

theorem satisfiesAlgAt_closeRing {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) (bi : List ℕ) (br : List S) (y : ℕ) (a : S) {φ : Formula R}
    (hφ : φ.IsLCAt bi.length br.length) :
    SatisfiesAlgAt A α bi (br ++ [a]) (φ.closeRing br.length y) ↔
      SatisfiesAlgAt A (α.updateRing y a) bi br φ := by
  have hrt : ∀ (bi' : List ℕ) (br' : List S) {t : RingTerm R},
      t.IsLCAt bi'.length br'.length →
      evalAlgRingAt A α bi' (br' ++ [a]) (t.closeRing br'.length y) =
        evalAlgRingAt A (α.updateRing y a) bi' br' t := by
    intro bi' br' t ht
    induction t generalizing bi' with
    | fvar z =>
      by_cases hzy : z =
        y <;> simp [RingTerm.closeRing_fvar, evalAlgRingAt, hzy]
    | bvar k =>
      simp [RingTerm.closeRing_bvar, evalAlgRingAt, List.getElem?_append_left ht]
    | oracle _ | app _ _ _ => rfl
    | add _ _ ih₁ ih₂ => simp [RingTerm.closeRing_add, evalAlgRingAt, ih₁ bi' ht.1,
      ih₂ bi' ht.2]
    | neg _ ih => simp [RingTerm.closeRing_neg, evalAlgRingAt, ih bi' ht]
    | mul _ _ ih₁ ih₂ => simp [RingTerm.closeRing_mul, evalAlgRingAt, ih₁ bi' ht.1,
      ih₂ bi' ht.2]
    | bigSum _ _ _ ih =>
      simp only [RingTerm.closeRing_bigSum, evalAlgRingAt, Assignment.updateRing_ind]
      exact Finset.sum_congr rfl fun n₀ _ ↦ ih (n₀ :: bi') (by simpa [RingTerm.isLCAt_fvar,
        RingTerm.isLCAt_bvar, RingTerm.isLCAt_oracle, RingTerm.isLCAt_app, RingTerm.isLCAt_add,
        RingTerm.isLCAt_neg, RingTerm.isLCAt_mul, RingTerm.isLCAt_bigSum] using ht.2)
  induction φ generalizing bi br with
  | eqInd _ _ => rfl
  | eqRing _ _ => simp [Formula.closeRing_eqRing, SatisfiesAlgAt, hrt bi br hφ.1,
    hrt bi br hφ.2]
  | not _ ih => simp [Formula.closeRing_not, SatisfiesAlgAt, ih bi br hφ]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.closeRing_or, Formula.closeRing_and, SatisfiesAlgAt, ih₁ bi br hφ.1,
      ih₂ bi br hφ.2]
  | forallInd _ _ ih =>
    exact forall_congr' fun n₀ ↦ ih (n₀ :: bi) br (by simpa [Formula.isLCAt_eqInd,
      Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
      Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
      Formula.isLCAt_existsRing] using hφ)
  | existsInd _ _ ih =>
    exact exists_congr fun n₀ ↦ ih (n₀ :: bi) br (by simpa [Formula.isLCAt_eqInd,
      Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
      Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
      Formula.isLCAt_existsRing] using hφ)
  | forallRing _ _ ih =>
    exact forall_congr' fun b ↦ by
      simpa [List.cons_append] using ih bi (b :: br) (by simpa [Formula.isLCAt_eqInd,
        Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
        Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
        Formula.isLCAt_existsRing] using hφ)
  | existsRing _ _ ih =>
    exact exists_congr fun b ↦ by
      simpa [List.cons_append] using ih bi (b :: br) (by simpa [Formula.isLCAt_eqInd,
        Formula.isLCAt_eqRing, Formula.isLCAt_not, Formula.isLCAt_or, Formula.isLCAt_and,
        Formula.isLCAt_forallInd, Formula.isLCAt_existsInd, Formula.isLCAt_forallRing,
        Formula.isLCAt_existsRing] using hφ)

theorem evalAlgRingAt_congr {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) {α₁ α₂ : Assignment S} (bi : List ℕ) (br : List S) {t : RingTerm R}
    (hi : ∀ i ∈ t.freeIndVars, α₁.ind i = α₂.ind i)
    (hr : ∀ y ∈ t.freeRingVars, α₁.ring y = α₂.ring y) :
    evalAlgRingAt A α₁ bi br t = evalAlgRingAt A α₂ bi br t := by
  have hind : ∀ (bi' : List ℕ) (s : IndTerm), (∀ i ∈ s.freeIndVars, α₁.ind i = α₂.ind i) →
      evalIndTermAt α₁.ind bi' s = evalIndTermAt α₂.ind bi' s := by
    intro bi' s hs
    induction s with
    | fvar i => exact hs i (Finset.mem_singleton_self i)
    | bvar _ => rfl
    | app _ _ _ ih =>
      simp [evalIndTermAt,
        fun j ↦ ih j fun i h ↦ hs i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)]
  induction t generalizing bi with
  | fvar y => exact hr y (Finset.mem_singleton_self y)
  | bvar _ => rfl
  | oracle s => simp [evalAlgRingAt, hind bi s hi]
  | app _ _ args =>
    simp [evalAlgRingAt,
      fun j ↦ hind bi (args j) fun i h ↦ hi i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)]
  | add _ _ ih₁ ih₂ =>
    simp [evalAlgRingAt, ih₁ bi (fun i h ↦ hi i (Finset.mem_union_left _ h))
        (fun y h ↦ hr y (Finset.mem_union_left _ h)),
      ih₂ bi (fun i h ↦ hi i (Finset.mem_union_right _ h))
        (fun y h ↦ hr y (Finset.mem_union_right _ h))]
  | neg _ ih => simp [evalAlgRingAt, ih bi hi hr]
  | mul _ _ ih₁ ih₂ =>
    simp [evalAlgRingAt, ih₁ bi (fun i h ↦ hi i (Finset.mem_union_left _ h))
        (fun y h ↦ hr y (Finset.mem_union_left _ h)),
      ih₂ bi (fun i h ↦ hi i (Finset.mem_union_right _ h))
        (fun y h ↦ hr y (Finset.mem_union_right _ h))]
  | bigSum _ bound _ ih =>
    simp only [evalAlgRingAt, hind bi bound fun i h ↦ hi i (Finset.mem_union_left _ h)]
    exact Finset.sum_congr rfl fun m _ ↦
      ih (m :: bi) (fun i h ↦ hi i (Finset.mem_union_right _ h)) hr

theorem satisfiesAlgAt_congr {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) {α₁ α₂ : Assignment S} (bi : List ℕ) (br : List S) {φ : Formula R}
    (hi : ∀ i ∈ φ.freeIndVars, α₁.ind i = α₂.ind i)
    (hr : ∀ y ∈ φ.freeRingVars, α₁.ring y = α₂.ring y) :
    SatisfiesAlgAt A α₁ bi br φ ↔ SatisfiesAlgAt A α₂ bi br φ := by
  have hind : ∀ (bi' : List ℕ) (s : IndTerm), (∀ i ∈ s.freeIndVars, α₁.ind i = α₂.ind i) →
      evalIndTermAt α₁.ind bi' s = evalIndTermAt α₂.ind bi' s := by
    intro bi' s hs
    induction s with
    | fvar i => exact hs i (Finset.mem_singleton_self i)
    | bvar _ => rfl
    | app _ _ _ ih =>
      simp [evalIndTermAt,
        fun j ↦ ih j fun i h ↦ hs i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)]
  induction φ generalizing bi br with
  | eqInd s₁ s₂ =>
    simp [SatisfiesAlgAt, hind bi s₁ fun i h ↦ hi i (Finset.mem_union_left _ h),
      hind bi s₂ fun i h ↦ hi i (Finset.mem_union_right _ h)]
  | eqRing _ _ =>
    simp [SatisfiesAlgAt, evalAlgRingAt_congr A bi br
        (fun i h ↦ hi i (Finset.mem_union_left _ h))
        (fun y h ↦ hr y (Finset.mem_union_left _ h)),
      evalAlgRingAt_congr A bi br
        (fun i h ↦ hi i (Finset.mem_union_right _ h))
        (fun y h ↦ hr y (Finset.mem_union_right _ h))]
  | not _ ih => simp [SatisfiesAlgAt, ih bi br hi hr]
  | or _ _ ih₁ ih₂ =>
    simp [SatisfiesAlgAt, ih₁ bi br (fun i h ↦ hi i (Finset.mem_union_left _ h))
        (fun y h ↦ hr y (Finset.mem_union_left _ h)),
      ih₂ bi br (fun i h ↦ hi i (Finset.mem_union_right _ h))
        (fun y h ↦ hr y (Finset.mem_union_right _ h))]
  | and _ _ ih₁ ih₂ =>
    simp [SatisfiesAlgAt, ih₁ bi br (fun i h ↦ hi i (Finset.mem_union_left _ h))
        (fun y h ↦ hr y (Finset.mem_union_left _ h)),
      ih₂ bi br (fun i h ↦ hi i (Finset.mem_union_right _ h))
        (fun y h ↦ hr y (Finset.mem_union_right _ h))]
  | forallInd _ _ ih => exact forall_congr' fun m ↦ ih (m :: bi) br hi hr
  | existsInd _ _ ih => exact exists_congr fun m ↦ ih (m :: bi) br hi hr
  | forallRing _ _ ih => exact forall_congr' fun a ↦ ih bi (a :: br) hi hr
  | existsRing _ _ ih => exact exists_congr fun a ↦ ih bi (a :: br) hi hr

theorem satisfiesAlg_congr {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) {α₁ α₂ : Assignment S} {φ : Formula R}
    (hi : ∀ i ∈ φ.freeIndVars, α₁.ind i = α₂.ind i)
    (hr : ∀ y ∈ φ.freeRingVars, α₁.ring y = α₂.ring y) :
    SatisfiesAlg A α₁ φ ↔ SatisfiesAlg A α₂ φ :=
  satisfiesAlgAt_congr A [] [] hi hr

theorem satisfiesAlg_psubst {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : ℕ → S) (α : Assignment S) {σ_i : ℕ → IndTerm} {σ_r : ℕ → RingTerm R}
    (hσi : ∀ v, (σ_i v).IsLC) (hσr : ∀ y, (σ_r y).IsLC) (φ : Formula R) :
    SatisfiesAlg A α (φ.psubst σ_i σ_r) ↔
      SatisfiesAlg A
        ⟨fun v ↦ evalIndTerm α.ind (σ_i v), fun y ↦ evalAlgRing A α (σ_r y)⟩ φ := by
  let β : Assignment S := ⟨fun v ↦ evalIndTerm α.ind (σ_i v), fun y ↦ evalAlgRing A α (σ_r y)⟩
  have hind_lc : ∀ (bi : List ℕ) {u : IndTerm}, u.IsLC →
      evalIndTermAt α.ind bi u = evalIndTerm α.ind u := by
    intro bi u hu
    induction u with
    | fvar _ => rfl
    | bvar k => exact False.elim (Nat.not_lt_zero k hu)
    | app _ _ _ ih => simp [evalIndTerm, evalIndTermAt, fun j ↦ ih j (hu j)]
  have hring_lc : ∀ (bi : List ℕ) (br : List S) {w : RingTerm R}, w.IsLC →
      evalAlgRingAt A α bi br w = evalAlgRing A α w := by
    intro bi br w hw
    have hgen : ∀ (pre_i : List ℕ) (pre_r : List S) {w' : RingTerm R},
        w'.IsLCAt pre_i.length pre_r.length →
        evalAlgRingAt A α (pre_i ++ bi) (pre_r ++ br) w' =
          evalAlgRingAt A α pre_i pre_r w' := by
      intro pre_i pre_r w'
      induction w' generalizing pre_i with
      | fvar _ => intro _; rfl
      | bvar k => intro hk; simp [evalAlgRingAt, List.getElem?_append_left hk]
      | oracle s =>
        intro hs
        have hseq : ∀ {u : IndTerm}, u.IsLCAt pre_i.length →
            evalIndTermAt α.ind (pre_i ++ bi) u = evalIndTermAt α.ind pre_i u := by
          intro u hu
          induction u with
          | fvar _ => rfl
          | bvar j => simp [evalIndTermAt, List.getElem?_append_left hu]
          | app _ _ _ ihu => simp [evalIndTermAt, fun j ↦ ihu j (hu j)]
        simp [evalAlgRingAt, hseq hs]
      | app _ _ args =>
        intro hs
        have hseq : ∀ {u : IndTerm}, u.IsLCAt pre_i.length →
            evalIndTermAt α.ind (pre_i ++ bi) u = evalIndTermAt α.ind pre_i u := by
          intro u hu
          induction u with
          | fvar _ => rfl
          | bvar j => simp [evalIndTermAt, List.getElem?_append_left hu]
          | app _ _ _ ihu => simp [evalIndTermAt, fun j ↦ ihu j (hu j)]
        simp [evalAlgRingAt, fun j ↦ hseq (hs j)]
      | add _ _ ih₁ ih₂ => intro h; simp [evalAlgRingAt, ih₁ pre_i h.1, ih₂ pre_i h.2]
      | neg _ ih => intro h; simp [evalAlgRingAt, ih pre_i h]
      | mul _ _ ih₁ ih₂ => intro h; simp [evalAlgRingAt, ih₁ pre_i h.1, ih₂ pre_i h.2]
      | bigSum _ bound _ ih =>
        intro ⟨hb, hbody⟩
        have hseq : ∀ {u : IndTerm}, u.IsLCAt pre_i.length →
            evalIndTermAt α.ind (pre_i ++ bi) u = evalIndTermAt α.ind pre_i u := by
          intro u hu
          induction u with
          | fvar _ => rfl
          | bvar j => simp [evalIndTermAt, List.getElem?_append_left hu]
          | app _ _ _ ihu => simp [evalIndTermAt, fun j ↦ ihu j (hu j)]
        simp only [evalAlgRingAt, hseq hb]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simpa [List.cons_append] using ih (m :: pre_i) (by simpa [RingTerm.isLCAt_fvar,
          RingTerm.isLCAt_bvar, RingTerm.isLCAt_oracle, RingTerm.isLCAt_app, RingTerm.isLCAt_add,
          RingTerm.isLCAt_neg, RingTerm.isLCAt_mul, RingTerm.isLCAt_bigSum] using hbody)
    simpa [evalAlgRing] using hgen [] [] hw
  have hind : ∀ (bi : List ℕ) (s : IndTerm),
      evalIndTermAt α.ind bi (s.psubst σ_i) = evalIndTermAt β.ind bi s := by
    intro bi s
    induction s with
    | fvar v => exact hind_lc bi (hσi v)
    | bvar _ => rfl
    | app _ _ _ ih => simp [IndTerm.psubst_app, evalIndTermAt, ih]
  have hring : ∀ (bi : List ℕ) (br : List S) (t : RingTerm R),
      evalAlgRingAt A α bi br (t.psubst σ_i σ_r) = evalAlgRingAt A β bi br t := by
    intro bi br t
    induction t generalizing bi with
    | fvar y => exact hring_lc bi br (hσr y)
    | bvar _ => rfl
    | oracle s => simp [RingTerm.psubst_oracle, evalAlgRingAt, hind bi s]
    | app _ _ _ => simp [RingTerm.psubst_app, evalAlgRingAt, hind bi]
    | add _ _ ih₁ ih₂ => simp [RingTerm.psubst_add, evalAlgRingAt, ih₁ bi, ih₂ bi]
    | neg _ ih => simp [RingTerm.psubst_neg, evalAlgRingAt, ih bi]
    | mul _ _ ih₁ ih₂ => simp [RingTerm.psubst_mul, evalAlgRingAt, ih₁ bi, ih₂ bi]
    | bigSum _ _ _ ih =>
      simp only [RingTerm.psubst_bigSum, evalAlgRingAt, hind bi]
      exact Finset.sum_congr rfl fun m _ ↦ ih (m :: bi)
  have hform : ∀ (bi : List ℕ) (br : List S) (ψ : Formula R),
      SatisfiesAlgAt A α bi br (ψ.psubst σ_i σ_r) ↔ SatisfiesAlgAt A β bi br ψ := by
    intro bi br ψ
    induction ψ generalizing bi br with
    | eqInd _ _ => simp [Formula.psubst_eqInd, SatisfiesAlgAt, hind bi]
    | eqRing _ _ => simp [Formula.psubst_eqRing, SatisfiesAlgAt, hring bi br]
    | not _ ih => simp [Formula.psubst_not, SatisfiesAlgAt, ih bi br]
    | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
      simp [Formula.psubst_or, Formula.psubst_and, SatisfiesAlgAt, ih₁ bi br, ih₂ bi br]
    | forallInd _ _ ih => exact forall_congr' fun m ↦ ih (m :: bi) br
    | existsInd _ _ ih => exact exists_congr fun m ↦ ih (m :: bi) br
    | forallRing _ _ ih => exact forall_congr' fun a ↦ ih bi (a :: br)
    | existsRing _ _ ih => exact exists_congr fun a ↦ ih bi (a :: br)
  exact hform [] [] φ

theorem satisfiesAlg_iff_satisfiesStd_of_isPureIndex {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] (hinj : Function.Injective (algebraMap R S))
    (A : ℕ → S) (A₀ : ℕ → R) (α : Assignment S) (α₀ : Assignment R)
    (h_ind : α.ind = α₀.ind) {φ : Formula R} (hφ : φ.isPureIndex = true) :
    SatisfiesAlg A α φ ↔ SatisfiesStd A₀ α₀ φ := by
  have hring : ∀ (bi : List ℕ) (br : List S) (br₀ : List R) (t : RingTerm R),
      t.isPureIndex = true →
      evalAlgRingAt A α bi br t = algebraMap R S (evalAlgRingAt A₀ α₀ bi br₀ t) := by
    intro bi br br₀ t ht
    induction t generalizing bi with
    | fvar _ | bvar _ | oracle _ => simp [RingTerm.isPureIndex_fvar, RingTerm.isPureIndex_bvar,
      RingTerm.isPureIndex_oracle] at ht
    | app _ _ _ => simp [evalAlgRingAt, h_ind]
    | add _ _ ih₁ ih₂ =>
      simp only [RingTerm.isPureIndex_add, Bool.and_eq_true] at ht
      simp [evalAlgRingAt, ih₁ bi ht.1, ih₂ bi ht.2]
    | neg _ ih => simp [evalAlgRingAt, ih bi ht]
    | mul _ _ ih₁ ih₂ =>
      simp only [RingTerm.isPureIndex_mul, Bool.and_eq_true] at ht
      simp [evalAlgRingAt, ih₁ bi ht.1, ih₂ bi ht.2]
    | bigSum _ _ _ ih =>
      simp only [evalAlgRingAt, h_ind, map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ ih (m :: bi) ht
  have hform : ∀ (bi : List ℕ) (br : List S) (br₀ : List R) (ψ : Formula R),
      ψ.isPureIndex = true →
      (SatisfiesAlgAt A α bi br ψ ↔ SatisfiesAlgAt A₀ α₀ bi br₀ ψ) := by
    intro bi br br₀ ψ hψ
    induction ψ generalizing bi br br₀ with
    | eqInd _ _ => simp [SatisfiesAlgAt, h_ind]
    | eqRing t₁ t₂ =>
      simp only [Formula.isPureIndex_eqRing, Bool.and_eq_true] at hψ
      simp only [SatisfiesAlgAt, hring bi br br₀ t₁ hψ.1, hring bi br br₀ t₂ hψ.2]
      exact hinj.eq_iff
    | not _ ih => simp [SatisfiesAlgAt, ih bi br br₀ hψ]
    | or _ _ ih₁ ih₂ =>
      simp only [Formula.isPureIndex_or, Bool.and_eq_true] at hψ
      simp [SatisfiesAlgAt, ih₁ bi br br₀ hψ.1, ih₂ bi br br₀ hψ.2]
    | and _ _ ih₁ ih₂ =>
      simp only [Formula.isPureIndex_and, Bool.and_eq_true] at hψ
      simp [SatisfiesAlgAt, ih₁ bi br br₀ hψ.1, ih₂ bi br br₀ hψ.2]
    | forallInd _ _ ih => exact forall_congr' fun m ↦ ih (m :: bi) br br₀ hψ
    | existsInd _ _ ih => exact exists_congr fun m ↦ ih (m :: bi) br br₀ hψ
    | forallRing _ _ | existsRing _ _ => simp [Formula.isPureIndex_forallRing,
      Formula.isPureIndex_existsRing] at hψ
  exact hform [] [] [] φ hφ

end Papers.arxiv_2105_07531

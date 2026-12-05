module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Cuconato, Jefferson de Barros Santos,
   Edward Hermann Haeusler, "A logical framework with a graph meta-language", arXiv:2106.13843,
   https://arxiv.org/abs/2106.13843. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Cslib.Logics.Propositional.NaturalDeduction.Lemmas
public import Papers.arxiv_2106_13843.RelativeFormulaRef

/-!
# Minimal Implicational Logic Embedding of Subformula-Property Natural Deduction

Formalizes the expressivity discussion of Section 2.3 (`main.tex:223-225`, citing Haeusler 2014
Section 2, Definitions 1–4 and Lemma 1) and the intuitionistic-to-classical rule reuse noted in
the Abstract (`main.tex:62`) of `arXiv:2106.13843`.

## Main definitions

* `Papers.arxiv_2106_13843.ImpFormula`: purely implicational propositional formulas (`M_→`).
* `Papers.arxiv_2106_13843.ImpFormula.toProposition`: embedding of `ImpFormula` into
  `Cslib.Logic.PL.Proposition`.
* `Papers.arxiv_2106_13843.MinImpDerivation`: Natural Deduction derivations in propositional
  minimal implicational logic (`ass`, `impI`, `impE`).
* `Papers.arxiv_2106_13843.NDRule`: backward Natural Deduction rule instance with conclusion
  and premise branches carrying newly discharged/introduced hypotheses.
* `Papers.arxiv_2106_13843.SysDeriv`: derivability in an arbitrary propositional ND rule
  system `R`.
* `Papers.arxiv_2106_13843.impChain` and `encodeRule`: Haeusler translation encoding each ND
  rule instance as a minimal implicational formula over formula atoms.

## Main results

* `ipl_derivable_implies_cpl` and `ipl_nd1_derivable_implies_cpl`: classical Natural Deduction
  (`CPL`) reuses all intuitionistic Natural Deduction (`IPL`) derivations (Abstract,
  `main.tex:62`, directly recalling `Cslib.Logic.PL.NaturalDeduction.derivableIn_weaken_ax`).
* `MinImpDerivation.toPLDerivation`: every minimal implicational derivation embeds faithfully
  into `Cslib.Logic.PL.NaturalDeduction.Derivation (IPL Atom)`.
* `sysDeriv_iff_minImp`: exact soundness and completeness of the minimal implicational
  embedding — for every finite ND rule system `R`, context `Γ`, and goal `A`,
  `SysDeriv (↑R) Γ A ↔ Nonempty (MinImpDerivation (R.image encodeRule ∪ Γ.image .atom) (.atom A))`,
  proved unconditionally via a canonical context-indexed Kripke model.
-/

public section

namespace Papers.arxiv_2106_13843

open Cslib.Logic.PL
open Cslib.Logic.PL.NaturalDeduction
open Cslib.Logic.InferenceSystem

section ClassicalReusesIntuitionistic

universe u

/-- Classical propositional Natural Deduction (`CPL`) reuses every derivation of intuitionistic
propositional Natural Deduction (`IPL`) (Abstract, `main.tex:62`), directly recalling
`Cslib.Logic.PL.NaturalDeduction.derivableIn_weaken_ax`. -/
theorem ipl_derivable_implies_cpl {Atom : Type u} [DecidableEq Atom]
    {Γ : Ctx Atom} {A : Proposition Atom}
    (h : DerivableIn (ND (IPL Atom)) (Γ ⊢ A)) :
    DerivableIn (ND (CPL Atom)) (Γ ⊢ A) :=
  derivableIn_weaken_ax h (Set.empty_subset _)

/-- Empty-context corollary: every intuitionistic theorem in `ND₁ (IPL Atom)` is a classical
theorem in `ND₁ (CPL Atom)` (Abstract, `main.tex:62`). -/
theorem ipl_nd1_derivable_implies_cpl {Atom : Type u} [DecidableEq Atom]
    {A : Proposition Atom} (h : DerivableIn (ND₁ (IPL Atom)) A) :
    DerivableIn (ND₁ (CPL Atom)) A :=
  derivableIn_nd₁_iff_derivableIn_nd_empty.mpr
    (ipl_derivable_implies_cpl (derivableIn_nd₁_iff_derivableIn_nd_empty.mp h))

end ClassicalReusesIntuitionistic

section MinimalImplicationalLogic

universe u

/-- Formulas of propositional minimal implicational logic `M_→` (`main.tex:224`). -/
inductive ImpFormula (Atom : Type u) : Type u where
  /-- Propositional atom. -/
  | atom (x : Atom)
  /-- Minimal implication `a → b`. -/
  | imp (a b : ImpFormula Atom)
  deriving DecidableEq

/-- Canonical embedding of minimal implicational formulas into `Cslib.Logic.PL.Proposition`. -/
@[expose]
def ImpFormula.toProposition {Atom : Type u} : ImpFormula Atom → Proposition Atom
  | .atom x => .atom x
  | .imp a b => .imp a.toProposition b.toProposition

/-- Natural Deduction derivations in propositional minimal implicational logic `M_→`. -/
inductive MinImpDerivation {Atom : Type u} [DecidableEq Atom] :
    Finset (ImpFormula Atom) → ImpFormula Atom → Type u where
  /-- Assumption rule. -/
  | ass {Γ : Finset (ImpFormula Atom)} {A : ImpFormula Atom} (h : A ∈ Γ) :
      MinImpDerivation Γ A
  /-- Implication introduction. -/
  | impI {Γ : Finset (ImpFormula Atom)} {A B : ImpFormula Atom} :
      MinImpDerivation (insert A Γ) B → MinImpDerivation Γ (.imp A B)
  /-- Implication elimination (modus ponens). -/
  | impE {Γ : Finset (ImpFormula Atom)} {A B : ImpFormula Atom} :
      MinImpDerivation Γ (.imp A B) → MinImpDerivation Γ A → MinImpDerivation Γ B

/-- Context weakening for minimal implicational Natural Deduction. -/
def MinImpDerivation.weaken {Atom : Type u} [DecidableEq Atom]
    {Γ Δ : Finset (ImpFormula Atom)} {A : ImpFormula Atom} (hsub : Γ ⊆ Δ) :
    MinImpDerivation Γ A → MinImpDerivation Δ A
  | .ass h => .ass (hsub h)
  | .impI d => .impI (d.weaken (Finset.insert_subset_insert _ hsub))
  | .impE d₁ d₂ => .impE (d₁.weaken hsub) (d₂.weaken hsub)

/-- Faithful translation of minimal implicational derivations into
`Cslib.Logic.PL.NaturalDeduction.Derivation (IPL Atom)`. -/
def MinImpDerivation.toPLDerivation {Atom : Type u} [DecidableEq Atom]
    {Γ : Finset (ImpFormula Atom)} {A : ImpFormula Atom} :
    MinImpDerivation Γ A →
      Derivation (IPL Atom) (Γ.image ImpFormula.toProposition) A.toProposition
  | .ass h => Derivation.ass (Finset.mem_image_of_mem ImpFormula.toProposition h)
  | .impI (A := A') d =>
    Derivation.impI _ (Finset.image_insert ImpFormula.toProposition A' Γ ▸ d.toPLDerivation)
  | .impE d₁ d₂ => Derivation.impE d₁.toPLDerivation d₂.toPLDerivation

end MinimalImplicationalLogic

section SubformulaNDSystems

universe u

/-- A single propositional Natural Deduction rule instance with conclusion `concl` and premise
branches `(Δᵢ, bᵢ)`, where `Δᵢ` lists the hypotheses newly introduced (discharged) on branch
`i` (`main.tex:223-224, 298-300`). -/
@[ext]
structure NDRule (F : Type u) where
  /-- Conclusion formula derived by the rule. -/
  concl : F
  /-- Premise branches `(newHypotheses, subgoalFormula)`. -/
  branches : List (List F × F)
  deriving DecidableEq

/-- A rule instance respects a finite subformula universe `S` when its conclusion, every branch
goal, and every introduced hypothesis belong to `S`. -/
def NDRule.WithinUniverse {F : Type u} (S : Finset F) (r : NDRule F) : Prop :=
  r.concl ∈ S ∧ ∀ br ∈ r.branches, br.2 ∈ S ∧ ∀ h ∈ br.1, h ∈ S

/-- Natural Deduction derivability in a rule system `R : Set (NDRule F)`. -/
inductive SysDeriv {F : Type u} [DecidableEq F] (R : Set (NDRule F)) :
    Finset F → F → Prop where
  /-- Assumption rule. -/
  | ass {Γ : Finset F} {A : F} (h : A ∈ Γ) : SysDeriv R Γ A
  /-- Application of a rule `r ∈ R` whose branches are all derivable under their extended
  contexts. -/
  | rule {Γ : Finset F} (r : NDRule F) (hr : r ∈ R)
      (hbr : ∀ br ∈ r.branches, SysDeriv R (br.1.foldr insert Γ) br.2) :
      SysDeriv R Γ r.concl

private lemma foldr_insert_subset_foldr_insert {F : Type u} [DecidableEq F]
    {Γ Δ : Finset F} (hsub : Γ ⊆ Δ) (hs : List F) :
    hs.foldr insert Γ ⊆ hs.foldr insert Δ := by
  induction hs with
  | nil => exact hsub
  | cons x xs ih => exact Finset.insert_subset_insert x ih

private lemma subset_foldr_insert {F : Type u} [DecidableEq F] (Γ : Finset F) (hs : List F) :
    Γ ⊆ hs.foldr insert Γ := by
  induction hs with
  | nil => exact Finset.Subset.rfl
  | cons x xs ih => exact ih.trans (Finset.subset_insert x _)

private lemma mem_foldr_insert_of_mem {F : Type u} [DecidableEq F] (Γ : Finset F)
    {hs : List F} {h : F} (hh : h ∈ hs) : h ∈ hs.foldr insert Γ := by
  induction hs with
  | nil => cases hh
  | cons x xs ih =>
    rcases List.mem_cons.mp hh with rfl | hxs
    · exact Finset.mem_insert_self h _
    · exact Finset.mem_insert_of_mem (ih hxs)

/-- Context weakening for `SysDeriv`. -/
theorem SysDeriv.weaken {F : Type u} [DecidableEq F] {R : Set (NDRule F)}
    {Γ Δ : Finset F} {A : F} (hsub : Γ ⊆ Δ) (hd : SysDeriv R Γ A) :
    SysDeriv R Δ A := by
  induction hd generalizing Δ with
  | ass h => exact .ass (hsub h)
  | rule r hr _ ih =>
    exact .rule r hr (fun br hbr ↦ ih br hbr (foldr_insert_subset_foldr_insert hsub br.1))

/-- Right-nested minimal implication `h₁ → h₂ → ... → hₘ → goal` encoding a single branch
`(hs, goal)`. -/
@[expose]
def impChain {F : Type u} (hs : List F) (goal : F) : ImpFormula F :=
  hs.foldr (fun h acc ↦ .imp (.atom h) acc) (.atom goal)

/-- Haeusler encoding of a Natural Deduction rule instance `r` as a single formula of minimal
implicational logic (`main.tex:224`). -/
@[expose]
def encodeRule {F : Type u} (r : NDRule F) : ImpFormula F :=
  r.branches.foldr (fun br acc ↦ .imp (impChain br.1 br.2) acc) (.atom r.concl)

private lemma minImp_impChain {F : Type u} [DecidableEq F]
    (Φ₀ : Finset (ImpFormula F)) (Γ : Finset F) (hs : List F) (goal : F)
    (hd : Nonempty (MinImpDerivation (Φ₀ ∪ (hs.foldr insert Γ).image ImpFormula.atom)
      (.atom goal))) :
    Nonempty (MinImpDerivation (Φ₀ ∪ Γ.image ImpFormula.atom) (impChain hs goal)) := by
  induction hs generalizing Φ₀ Γ with
  | nil => exact hd
  | cons x xs ih =>
    have hsub :
        Φ₀ ∪ (insert x (xs.foldr insert Γ)).image ImpFormula.atom ⊆
          insert (.atom x) (Φ₀ ∪ (xs.foldr insert Γ).image ImpFormula.atom) := by
      intro φ hφ
      rcases Finset.mem_union.mp hφ with h1 | h2
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)
      · rw [Finset.image_insert] at h2
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h3)
    have h1 :
        Nonempty (MinImpDerivation
          (insert (.atom x) (Φ₀ ∪ (xs.foldr insert Γ).image ImpFormula.atom))
          (.atom goal)) := by
      rcases hd with ⟨d⟩
      exact ⟨d.weaken hsub⟩
    have h2 :
        Nonempty (MinImpDerivation
          (insert (.atom x) Φ₀ ∪ (xs.foldr insert Γ).image ImpFormula.atom)
          (.atom goal)) := by
      rcases h1 with ⟨d⟩
      refine ⟨d.weaken ?_⟩
      intro φ hφ
      rcases Finset.mem_insert.mp hφ with rfl | hrest
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · rcases Finset.mem_union.mp hrest with hΦ | himg
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hΦ)
        · exact Finset.mem_union_right _ himg
    rcases ih (insert (.atom x) Φ₀) Γ h2 with ⟨d'⟩
    have hsub2 :
        insert (.atom x) Φ₀ ∪ Γ.image ImpFormula.atom ⊆
          insert (.atom x) (Φ₀ ∪ Γ.image ImpFormula.atom) := by
      intro φ hφ
      rcases Finset.mem_union.mp hφ with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | hΦ
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hΦ)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h2)
    exact ⟨.impI (d'.weaken hsub2)⟩

private lemma minImp_elim_branches {F : Type u} [DecidableEq F]
    {Φ : Finset (ImpFormula F)} {target : ImpFormula F}
    (brs : List (List F × F))
    (hrule : Nonempty (MinImpDerivation Φ
      (brs.foldr (fun br acc ↦ .imp (impChain br.1 br.2) acc) target)))
    (hbrs : ∀ br ∈ brs, Nonempty (MinImpDerivation Φ (impChain br.1 br.2))) :
    Nonempty (MinImpDerivation Φ target) := by
  induction brs with
  | nil => exact hrule
  | cons br rest ih =>
    rcases hrule with ⟨drule⟩
    rcases hbrs br (List.mem_cons_self ..) with ⟨dbr⟩
    exact ih ⟨.impE drule dbr⟩ (fun b hb ↦ hbrs b (List.mem_cons_of_mem _ hb))

/-- Forward embedding: every derivation in a finite ND rule system `R` embeds into minimal
implicational logic `M_→` using the rule encodings `encodeRule` (`main.tex:224`). -/
theorem sysDeriv_to_minImp {F : Type u} [DecidableEq F]
    (R : Finset (NDRule F)) {Γ : Finset F} {A : F}
    (hd : SysDeriv (↑R : Set (NDRule F)) Γ A) :
    Nonempty (MinImpDerivation (R.image encodeRule ∪ Γ.image ImpFormula.atom) (.atom A)) := by
  induction hd with
  | ass h =>
    exact ⟨.ass (Finset.mem_union_right _ (Finset.mem_image_of_mem ImpFormula.atom h))⟩
  | @rule Γ r hr _ ih =>
    have hrule :
        Nonempty (MinImpDerivation (R.image encodeRule ∪ Γ.image ImpFormula.atom) (encodeRule r)) :=
      ⟨.ass (Finset.mem_union_left _ (Finset.mem_image_of_mem encodeRule hr))⟩
    refine minImp_elim_branches r.branches hrule ?_
    intro br hbr
    exact minImp_impChain (R.image encodeRule) Γ br.1 br.2 (ih br hbr)

/-- Canonical context-indexed Kripke satisfaction relation for proving conservativity of the
minimal implicational embedding. -/
def kripkeSat {F : Type u} [DecidableEq F] (R : Set (NDRule F)) :
    Finset F → ImpFormula F → Prop
  | Γ, .atom f => SysDeriv R Γ f
  | Γ, .imp φ ψ => ∀ Δ : Finset F, Γ ⊆ Δ → kripkeSat R Δ φ → kripkeSat R Δ ψ

/-- Monotonicity of canonical Kripke satisfaction along context inclusion. -/
theorem kripkeSat_mono {F : Type u} [DecidableEq F] {R : Set (NDRule F)}
    {Γ Δ : Finset F} {φ : ImpFormula F} (hsub : Γ ⊆ Δ) (h : kripkeSat R Γ φ) :
    kripkeSat R Δ φ := by
  cases φ with
  | atom f => exact h.weaken hsub
  | imp φ₁ φ₂ => intro Ω hΔΩ h1; exact h Ω (hsub.trans hΔΩ) h1

/-- Soundness of minimal implicational Natural Deduction for the canonical Kripke model. -/
theorem minImp_kripke_sound {F : Type u} [DecidableEq F] {R : Set (NDRule F)}
    {Φ : Finset (ImpFormula F)} {φ : ImpFormula F}
    (d : MinImpDerivation Φ φ) :
    ∀ Γ : Finset F, (∀ ψ ∈ Φ, kripkeSat R Γ ψ) → kripkeSat R Γ φ := by
  induction d with
  | ass h => intro Γ hΓ; exact hΓ _ h
  | impI _ ih =>
    intro Γ hΓ Δ hΓΔ hA
    refine ih Δ ?_
    intro ψ hψ
    rcases Finset.mem_insert.mp hψ with rfl | hΦ
    · exact hA
    · exact kripkeSat_mono hΓΔ (hΓ ψ hΦ)
  | impE _ _ ih₁ ih₂ =>
    intro Γ hΓ
    exact ih₁ Γ hΓ Γ Finset.Subset.rfl (ih₂ Γ hΓ)

private lemma kripkeSat_impChain_elim {F : Type u} [DecidableEq F] {R : Set (NDRule F)}
    (hs : List F) (goal : F) {Γ : Finset F} (h : kripkeSat R Γ (impChain hs goal)) :
    SysDeriv R (hs.foldr insert Γ) goal := by
  have hgen : ∀ (Δ : Finset F), Γ ⊆ Δ → (∀ x ∈ hs, x ∈ Δ) → SysDeriv R Δ goal := by
    induction hs generalizing Γ with
    | nil =>
      intro Δ hΓΔ _
      exact h.weaken hΓΔ
    | cons x xs ih =>
      intro Δ hΓΔ hxs
      have hx : kripkeSat R Δ (.atom x) := .ass (hxs x (List.mem_cons_self ..))
      have hrest : kripkeSat R Δ (impChain xs goal) := h Δ hΓΔ hx
      exact ih hrest Δ Finset.Subset.rfl (fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy))
  exact hgen (hs.foldr insert Γ) (subset_foldr_insert Γ hs)
    (fun x hx ↦ mem_foldr_insert_of_mem Γ hx)

private lemma kripkeSat_encodeBranches {F : Type u} [DecidableEq F] {R : Set (NDRule F)}
    (concl : F) (brs : List (List F × F)) :
    ∀ (Γ : Finset F),
      (∀ Δ : Finset F, Γ ⊆ Δ →
        (∀ br ∈ brs, SysDeriv R (br.1.foldr insert Δ) br.2) → SysDeriv R Δ concl) →
      kripkeSat R Γ (brs.foldr (fun br acc ↦ .imp (impChain br.1 br.2) acc) (.atom concl)) := by
  induction brs with
  | nil =>
    intro Γ hstep
    exact hstep Γ Finset.Subset.rfl (fun _ h ↦ False.elim (List.not_mem_nil h))
  | cons br rest ih =>
    intro Γ hstep Δ hΓΔ hbr
    refine ih Δ (fun Ω hΔΩ hrest ↦ hstep Ω (hΓΔ.trans hΔΩ) ?_)
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact kripkeSat_impChain_elim b.1 b.2 (kripkeSat_mono hΔΩ hbr)
    · exact hrest b hb'

/-- Every rule encoding `encodeRule r` for `r ∈ R` is valid at every world `Γ` of the canonical
Kripke model. -/
theorem kripkeSat_encodeRule {F : Type u} [DecidableEq F] {R : Set (NDRule F)}
    {r : NDRule F} (hr : r ∈ R) (Γ : Finset F) :
    kripkeSat R Γ (encodeRule r) := by
  refine kripkeSat_encodeBranches r.concl r.branches Γ ?_
  intro Δ _ hbr
  exact .rule r hr hbr

/-- Conservativity (faithfulness) of the minimal implicational embedding: any `M_→` derivation
of `.atom A` from `R.image encodeRule ∪ Γ.image .atom` yields an actual derivation in `R`. -/
theorem minImp_to_sysDeriv {F : Type u} [DecidableEq F]
    (R : Finset (NDRule F)) {Γ : Finset F} {A : F}
    (hd : Nonempty (MinImpDerivation (R.image encodeRule ∪ Γ.image ImpFormula.atom) (.atom A))) :
    SysDeriv (↑R : Set (NDRule F)) Γ A := by
  rcases hd with ⟨d⟩
  refine minImp_kripke_sound d Γ ?_
  intro ψ hψ
  rcases Finset.mem_union.mp hψ with hR | hΓ
  · rcases Finset.mem_image.mp hR with ⟨r, hr, rfl⟩
    exact kripkeSat_encodeRule (Finset.mem_coe.mpr hr) Γ
  · rcases Finset.mem_image.mp hΓ with ⟨x, hx, rfl⟩
    exact .ass hx

/-- Main Expressivity Embedding Theorem (`main.tex:223-224`, Haeusler 2014 Lemma 1):
derivability in any finite propositional Natural Deduction rule system `R` is equivalent to
derivability in propositional minimal implicational logic `M_→` from the encoded rules. -/
theorem sysDeriv_iff_minImp {F : Type u} [DecidableEq F]
    (R : Finset (NDRule F)) (Γ : Finset F) (A : F) :
    SysDeriv (↑R : Set (NDRule F)) Γ A ↔
      Nonempty (MinImpDerivation (R.image encodeRule ∪ Γ.image ImpFormula.atom) (.atom A)) :=
  ⟨sysDeriv_to_minImp R, minImp_to_sysDeriv R⟩

/-- Non-degenerate concrete instantiation of `sysDeriv_iff_minImp` on a finite subformula-closed
ND system containing `∧I`, `→E`, and `→I` instances deriving the Figure 3 formula
`((A ∧ B) → C) → (B → (A → C))`. -/
theorem subformulaND_embedding_witness :
    let a : Proposition ℕ := .atom 0
    let b : Proposition ℕ := .atom 1
    let c : Proposition ℕ := .atom 2
    let ab : Proposition ℕ := .and a b
    let abc : Proposition ℕ := .imp ab c
    let ac : Proposition ℕ := .imp a c
    let bac : Proposition ℕ := .imp b ac
    let goal : Proposition ℕ := .imp abc bac
    let rAndI : NDRule (Proposition ℕ) := ⟨ab, [([], a), ([], b)]⟩
    let rImpE : NDRule (Proposition ℕ) := ⟨c, [([], abc), ([], ab)]⟩
    let rImpI1 : NDRule (Proposition ℕ) := ⟨ac, [([a], c)]⟩
    let rImpI2 : NDRule (Proposition ℕ) := ⟨bac, [([b], ac)]⟩
    let rImpI3 : NDRule (Proposition ℕ) := ⟨goal, [([abc], bac)]⟩
    let R : Finset (NDRule (Proposition ℕ)) := {rAndI, rImpE, rImpI1, rImpI2, rImpI3}
    (∀ r ∈ R, r.WithinUniverse (subformulas goal)) ∧
    SysDeriv (↑R : Set (NDRule (Proposition ℕ))) ∅ goal ∧
    Nonempty (MinImpDerivation (R.image encodeRule ∪ (∅ : Finset (Proposition ℕ)).image
      ImpFormula.atom) (.atom goal)) := by
  intro a b c ab abc ac bac goal rAndI rImpE rImpI1 rImpI2 rImpI3 R
  have ha : a ∈ subformulas goal :=
    mem_subformulas_iff.mpr (.impLeft (.impLeft (.andLeft (.refl a))))
  have hb : b ∈ subformulas goal :=
    mem_subformulas_iff.mpr (.impLeft (.impLeft (.andRight (.refl b))))
  have hc : c ∈ subformulas goal := mem_subformulas_iff.mpr (.impLeft (.impRight (.refl c)))
  have hab : ab ∈ subformulas goal := mem_subformulas_iff.mpr (.impLeft (.impLeft (.refl ab)))
  have habc : abc ∈ subformulas goal := mem_subformulas_iff.mpr (.impLeft (.refl abc))
  have hac : ac ∈ subformulas goal := mem_subformulas_iff.mpr (.impRight (.impRight (.refl ac)))
  have hbac : bac ∈ subformulas goal := mem_subformulas_iff.mpr (.impRight (.refl bac))
  have hgoal : goal ∈ subformulas goal := self_mem_subformulas goal
  have hwithin : ∀ r ∈ R, r.WithinUniverse (subformulas goal) := by
    intro r hr
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · refine ⟨hab, ?_⟩
      intro br hbr
      simp only [rAndI, List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl
      · exact ⟨ha, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
      · exact ⟨hb, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    · refine ⟨hc, ?_⟩
      intro br hbr
      simp only [rImpE, List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl
      · exact ⟨habc, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
      · exact ⟨hab, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    · refine ⟨hac, ?_⟩
      intro br hbr
      simp only [rImpI1, List.mem_singleton] at hbr
      subst hbr
      refine ⟨hc, fun x hx ↦ ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx; exact ha
    · refine ⟨hbac, ?_⟩
      intro br hbr
      simp only [rImpI2, List.mem_singleton] at hbr
      subst hbr
      refine ⟨hac, fun x hx ↦ ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx; exact hb
    · refine ⟨hgoal, ?_⟩
      intro br hbr
      simp only [rImpI3, List.mem_singleton] at hbr
      subst hbr
      refine ⟨hbac, fun x hx ↦ ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx; exact habc
  have hderiv : SysDeriv (↑R : Set (NDRule (Proposition ℕ))) ∅ goal := by
    refine SysDeriv.rule rImpI3 (by simp [R]) ?_
    intro br hbr
    simp only [rImpI3, List.mem_singleton] at hbr
    subst hbr
    refine SysDeriv.rule rImpI2 (by simp [R]) ?_
    intro br hbr
    simp only [rImpI2, List.mem_singleton] at hbr
    subst hbr
    refine SysDeriv.rule rImpI1 (by simp [R]) ?_
    intro br hbr
    simp only [rImpI1, List.mem_singleton] at hbr
    subst hbr
    refine SysDeriv.rule rImpE (by simp [R]) ?_
    intro br hbr
    simp only [rImpE, List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact .ass (by simp)
    · refine SysDeriv.rule rAndI (by simp [R]) ?_
      intro br' hbr'
      simp only [rAndI, List.mem_cons, List.not_mem_nil, or_false] at hbr'
      rcases hbr' with rfl | rfl
      · exact .ass (by simp)
      · exact .ass (by simp)
  exact ⟨hwithin, hderiv, (sysDeriv_iff_minImp R ∅ goal).mp hderiv⟩

end SubformulaNDSystems

end Papers.arxiv_2106_13843

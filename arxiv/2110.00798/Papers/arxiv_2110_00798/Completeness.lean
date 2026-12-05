module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "A Framework for
   Intuitionistic Grammar Logics", arXiv:2110.00798, https://arxiv.org/abs/2110.00798
   (2021). Original paper copyright (c) 2021 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2110_00798.CanonicalModel
public import Mathlib.Order.Basic
public import Mathlib.Order.Fin.Basic

/-!
# Truth Lemma, Strong Completeness, and Intended-Domain Extension Separations

Section 3 Truth Lemma (`\label{lem:truth-lemma}`) and Completeness Theorem
(`\label{thm:complete-ikma}`) for Tim S. Lyon, *A Framework for Intuitionistic Grammar Logics*
(`arXiv:2110.00798`, `body-2.tex`), together with unified
soundness-and-completeness characterizations and concrete multi-world extension separations:

- Truth Lemma (`\label{lem:truth-lemma}`): `CanonicalWorld.forces_iff`, equating canonical
  forcing $M^C(\Sigma, \mathcal{A}), w \Vdash^{\Sigma} A$ with membership $A \in w.\mathrm{left}$.
- Strong Completeness (`\label{thm:complete-ikma}`): `GrammarFormula.Derives.of_entailsInExt`
  and theorem completeness `GrammarFormula.Theorem.of_validInExt`.
- Unified soundness-and-completeness equivalences (`GrammarFormula.derives_iff_entailsInExt`,
  `GrammarFormula.theorem_iff_validInExt`, universe-lifted variants
  `GrammarFormula.derives_iff_entailsInExt_ulift` and
  `GrammarFormula.theorem_iff_validInExt_ulift`, base-logic `∅` characterizations, and concrete
  countable polarized specializations on `EwaldAlphabet` and `NatAlphabet`).
- Concrete six-world intended-domain bi-relational model `Fin 3 × Bool` over `EwaldAlphabet`
  satisfying seriality $\mathrm{D}_a$ and transitivity $\mathrm{4}_a$ while simultaneously
  refuting reflexivity $\mathrm{T}_a$, symmetry $\mathrm{B}_a$, converse seriality
  $\mathrm{D}_{\overline{a}}$, and classical excluded middle.

## Main declarations

- `CanonicalWorld.forces_iff`.
- `GrammarFormula.Derives.of_entailsInExt`, `GrammarFormula.Theorem.of_validInExt`,
  `GrammarFormula.derives_iff_entailsInExt`, `GrammarFormula.theorem_iff_validInExt`,
  `GrammarFormula.derives_iff_entailsInExt_ulift`,
  `GrammarFormula.theorem_iff_validInExt_ulift`, `GrammarFormula.derives_empty_iff`,
  `GrammarFormula.theorem_empty_iff`, `GrammarFormula.derives_iff_entailsInExt_ewald`,
  `GrammarFormula.derives_iff_entailsInExt_nat`.
- `SetRel.finThreeBoolRel`, `instIsBiRelationalFinThreeBoolRel`, `GrammarAxiom.d4Forward`,
  `GrammarAxiom.satisfiesAxioms_finThreeBoolRel`, `GrammarFormula.finThreeBoolVal`,
  `GrammarFormula.d4Forward_separations`.

## Source correspondence

- `body-2.tex` (`\label{lem:truth-lemma}`, lines 122–142):
  `CanonicalWorld.forces_iff`.
- `body-2.tex` (`\label{thm:complete-ikma}`, lines 145–151):
  `GrammarFormula.Derives.of_entailsInExt`, `GrammarFormula.Theorem.of_validInExt`,
  `GrammarFormula.derives_iff_entailsInExt`, `GrammarFormula.theorem_iff_validInExt`.
-/

@[expose] public section

universe u v z

namespace Papers.arxiv_2110_00798

/-! ### Truth Lemma -/

namespace CanonicalWorld

section TruthLemma
variable {α : Type u} [Converse α] {P : Type v} {𝒜 : Set (GrammarAxiom α)}

/-- Truth Lemma (`\label{lem:truth-lemma}`): in the canonical model $M^C(\Sigma, \mathcal{A})$,
a world $w = (\mathscr{A}, \mathscr{B}) \in W^C$ forces `φ` if and only if `φ ∈ w.left`. -/
theorem forces_iff (w : CanonicalWorld α P 𝒜) (φ : GrammarFormula α P) :
    GrammarFormula.Forces (canonicalRel α P 𝒜) (canonicalVal α P 𝒜) w φ ↔ φ ∈ w.left := by
  induction φ generalizing w with
  | var p => rfl
  | bot =>
    simp only [GrammarFormula.forces_bot]
    exact ⟨False.elim, fun hbot ↦ w.saturated.not_bot_mem hbot⟩
  | or ψ χ ih₁ ih₂ =>
    simp only [GrammarFormula.forces_or, ih₁, ih₂]
    exact w.saturated.or_mem_iff.symm
  | and ψ χ ih₁ ih₂ =>
    simp only [GrammarFormula.forces_and, ih₁, ih₂]
    exact w.saturated.and_mem_iff.symm
  | imp ψ χ ih₁ ih₂ =>
    refine ⟨fun h ↦ ?_, fun himp u hwu hψ ↦ ?_⟩
    · by_contra hnot
      have hnder : ¬ GrammarFormula.Derives 𝒜 (insert ψ w.left) χ := by
        intro hder
        exact hnot (w.saturated.deduct_closed (GrammarFormula.derives_insert_iff.mp hder))
      have hcons : GrammarFormula.ConsistentPair 𝒜 (insert ψ w.left) {χ} :=
        GrammarFormula.ConsistentPair.not_derives_iff.mp hnder
      obtain ⟨Γ', Δ', hΓ', hΔ', hsat'⟩ := hcons.exists_saturatedPair_superset
      let u : CanonicalWorld α P 𝒜 := mk Γ' Δ' hsat'
      have hwu : w ≤ u := le_iff.mpr ((Set.subset_insert ψ w.left).trans hΓ')
      have hψu : GrammarFormula.Forces (canonicalRel α P 𝒜) (canonicalVal α P 𝒜) u ψ :=
        (ih₁ u).mpr (hΓ' (Set.mem_insert ψ w.left))
      have hχu : GrammarFormula.Forces (canonicalRel α P 𝒜) (canonicalVal α P 𝒜) u χ :=
        h hwu hψu
      exact (u.saturated.mem_left_iff_not_mem_right.mp ((ih₂ u).mp hχu))
        (hΔ' (Set.mem_singleton χ))
    · have himp_u : ψ.imp χ ∈ u.left := (le_iff.mp hwu) himp
      have hψ_u : ψ ∈ u.left := (ih₁ u).mp hψ
      exact (ih₂ u).mpr (u.saturated.deduct_closed
        (GrammarFormula.derives_mp (GrammarFormula.derives_hyp himp_u)
          (GrammarFormula.derives_hyp hψ_u)))
  | dia x ψ ih =>
    simp only [GrammarFormula.forces_dia]
    rw [dia_mem_iff]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ ih u
  | box x ψ ih =>
    simp only [GrammarFormula.forces_box]
    rw [box_mem_iff]
    exact forall₂_congr fun _ v ↦ forall₂_congr fun _ _ ↦ ih v

end TruthLemma

end CanonicalWorld

/-! ### Completeness and Unified Soundness–Completeness Equivalences -/

namespace GrammarFormula

section Completeness
variable {α : Type u} [Converse α] {P : Type v}
variable {𝒜 : Set (GrammarAxiom α)} {Γ : Set (GrammarFormula α P)} {φ : GrammarFormula α P}

/-- Completeness (`\label{thm:complete-ikma}`): semantic entailment over bi-relational
`(α, 𝒜)`-models in `Type (max u v)` implies syntactic derivability `Derives 𝒜 Γ φ`. -/
theorem Derives.of_entailsInExt (h : EntailsInExt.{u, v, max u v} 𝒜 Γ φ) :
    Derives 𝒜 Γ φ := by
  by_contra hnder
  have hcons : ConsistentPair 𝒜 Γ {φ} := ConsistentPair.not_derives_iff.mp hnder
  obtain ⟨Γ', Δ', hΓ', hΔ', hsat'⟩ := hcons.exists_saturatedPair_superset
  let w : CanonicalWorld α P 𝒜 := CanonicalWorld.mk Γ' Δ' hsat'
  have hforcesΓ : ∀ ψ ∈ Γ, Forces (canonicalRel α P 𝒜) (canonicalVal α P 𝒜) w ψ :=
    fun ψ hψ ↦ (CanonicalWorld.forces_iff w ψ).mpr (hΓ' hψ)
  have hforcesφ : Forces (canonicalRel α P 𝒜) (canonicalVal α P 𝒜) w φ :=
    h (CanonicalWorld α P 𝒜) (canonicalRel α P 𝒜) CanonicalWorld.satisfiesAxioms
      (canonicalVal α P 𝒜) w hforcesΓ
  exact (w.saturated.mem_left_iff_not_mem_right.mp
    ((CanonicalWorld.forces_iff w φ).mp hforcesφ)) (hΔ' (Set.mem_singleton φ))

/-- Theorem completeness: validity over bi-relational `(α, 𝒜)`-models in `Type (max u v)` implies
syntactic provability `Theorem 𝒜 φ`. -/
theorem Theorem.of_validInExt (h : ValidInExt.{u, v, max u v} 𝒜 φ) :
    Theorem 𝒜 φ := by
  have hder : Derives 𝒜 (∅ : Set (GrammarFormula α P)) φ :=
    Derives.of_entailsInExt ((entailsInExt_empty_set_iff 𝒜 φ).mpr h)
  rcases hder with ⟨L, hL, hthm⟩
  have hnil : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun ψ hψ ↦ hL ψ hψ
  subst hnil
  exact .mp hthm Theorem.top

/-- Soundness and completeness for local derivability: `Γ ⊢_𝒜^Σ φ` if and only if
`Γ ⊩_𝒜^Σ φ` across bi-relational `(α, 𝒜)`-models in `Type (max u v)`. -/
theorem derives_iff_entailsInExt :
    Derives 𝒜 Γ φ ↔ EntailsInExt.{u, v, max u v} 𝒜 Γ φ :=
  ⟨Derives.entailsInExt, Derives.of_entailsInExt⟩

/-- Soundness and completeness for theorems: `⊢_𝒜^Σ φ` if and only if `⊩_𝒜^Σ φ` across
bi-relational `(α, 𝒜)`-models in `Type (max u v)`. -/
theorem theorem_iff_validInExt :
    Theorem 𝒜 φ ↔ ValidInExt.{u, v, max u v} 𝒜 φ :=
  ⟨Theorem.validInExt, Theorem.of_validInExt⟩

/-- Universe-lifted soundness and completeness for local derivability across world carriers in
`Type (max u v z)`. -/
theorem derives_iff_entailsInExt_ulift :
    Derives 𝒜 Γ φ ↔ EntailsInExt.{u, v, max u v z} 𝒜 Γ φ :=
  ⟨Derives.entailsInExt,
    fun h ↦ Derives.of_entailsInExt (entailsInExt_of_ulift.{u, v, max u v, z} h)⟩

/-- Universe-lifted soundness and completeness for theorems across world carriers in
`Type (max u v z)`. -/
theorem theorem_iff_validInExt_ulift :
    Theorem 𝒜 φ ↔ ValidInExt.{u, v, max u v z} 𝒜 φ :=
  ⟨Theorem.validInExt, fun h ↦ Theorem.of_validInExt (validInExt_of_ulift.{u, v, max u v, z} h)⟩

/-- Base-logic (Remark 1) soundness and completeness for local derivability when `𝒜 = ∅`. -/
theorem derives_empty_iff :
    Derives (∅ : Set (GrammarAxiom α)) Γ φ ↔
      ∀ (W : Type (max u v)) [Nonempty W] [Preorder W] (R : α → SetRel W W) [IsBiRelational R]
        (V : P → UpperSet W) (w : W), (∀ ψ ∈ Γ, Forces R V w ψ) → Forces R V w φ := by
  rw [derives_iff_entailsInExt, entailsInExt_empty_iff]

/-- Base-logic (Remark 1) soundness and completeness for theorems when `𝒜 = ∅`. -/
theorem theorem_empty_iff :
    Theorem (∅ : Set (GrammarAxiom α)) φ ↔
      ∀ (W : Type (max u v)) [Nonempty W] [Preorder W] (R : α → SetRel W W) [IsBiRelational R]
        (V : P → UpperSet W), ValidInModel R V φ := by
  rw [theorem_iff_validInExt, validInExt_empty_iff]

/-- Concrete polarized `Type 0` specialization of soundness and completeness for
`EwaldAlphabet` (`Unit ⊕ Unit`) over countable atoms `ℕ`. -/
theorem derives_iff_entailsInExt_ewald (𝒜 : Set (GrammarAxiom EwaldAlphabet))
    (Γ : Set (GrammarFormula EwaldAlphabet ℕ)) (φ : GrammarFormula EwaldAlphabet ℕ) :
    Derives 𝒜 Γ φ ↔ EntailsInExt.{0, 0, 0} 𝒜 Γ φ :=
  derives_iff_entailsInExt

/-- Concrete polarized `Type 0` specialization of soundness and completeness for
`NatAlphabet` (`ℕ ⊕ ℕ`) over denumerable atoms `ℕ`. -/
theorem derives_iff_entailsInExt_nat (𝒜 : Set (GrammarAxiom NatAlphabet))
    (Γ : Set (GrammarFormula NatAlphabet ℕ)) (φ : GrammarFormula NatAlphabet ℕ) :
    Derives 𝒜 Γ φ ↔ EntailsInExt.{0, 0, 0} 𝒜 Γ φ :=
  derives_iff_entailsInExt

end Completeness

end GrammarFormula

/-! ### Concrete Intended-Domain Extension Witness and Axiom Separations -/

namespace SetRel

/-- Six-world bi-relational accessibility family on `Fin 3 × Bool` over `EwaldAlphabet`
(`Unit ⊕ Unit`), where the forward character relates `(i, b₁)` to `(j, b₂)` iff
`i < j ∨ (i = 2 ∧ j = 2)` and the backward character is its converse. -/
def finThreeBoolRel : EwaldAlphabet → SetRel (Fin 3 × Bool) (Fin 3 × Bool)
  | .inl () => {p | p.1.1 < p.2.1 ∨ (p.1.1 = 2 ∧ p.2.1 = 2)}
  | .inr () => {p | p.2.1 < p.1.1 ∨ (p.2.1 = 2 ∧ p.1.1 = 2)}

/-- Forward character accessibility in `SetRel.finThreeBoolRel`. -/
@[simp, grind =] lemma mem_finThreeBoolRel_inl {w v : Fin 3 × Bool} :
    (w, v) ∈ finThreeBoolRel (.inl ()) ↔ w.1 < v.1 ∨ (w.1 = 2 ∧ v.1 = 2) := Iff.rfl

/-- Backward character accessibility in `SetRel.finThreeBoolRel`. -/
@[simp, grind =] lemma mem_finThreeBoolRel_inr {w v : Fin 3 × Bool} :
    (w, v) ∈ finThreeBoolRel (.inr ()) ↔ v.1 < w.1 ∨ (v.1 = 2 ∧ w.1 = 2) := Iff.rfl

end SetRel

/-- The six-world accessibility family `SetRel.finThreeBoolRel` on `Fin 3 × Bool` is
bi-relational (`IsBiRelational`). -/
instance instIsBiRelationalFinThreeBoolRel : IsBiRelational SetRel.finThreeBoolRel :=
  IsBiRelational.of_f2_f3
    (hf2 := by
      intro x w w' v hww' hwv
      have hi : w.1.1 ≤ w'.1.1 := hww'.1
      cases x with
      | inl a =>
        rcases a with ⟨⟩
        refine ⟨(2, true), ?_, ⟨Fin.le_last v.1, Bool.le_true v.2⟩⟩
        simp only [SetRel.mem_finThreeBoolRel_inl, Fin.lt_def, Fin.ext_iff]
        rcases w'.1 with ⟨_ | _ | _ | k, hk⟩
        · exact Or.inl (by change (0 : ℕ) < 2; omega)
        · exact Or.inl (by change (1 : ℕ) < 2; omega)
        · exact Or.inr ⟨rfl, trivial⟩
        · exact absurd hk (by omega)
      | inr a =>
        rcases a with ⟨⟩
        refine ⟨v, ?_, le_rfl⟩
        simp only [SetRel.mem_finThreeBoolRel_inr, Fin.lt_def, Fin.ext_iff] at hwv ⊢
        omega)
    (hf3 := by
      intro x w u
      cases x with
      | inl a => rcases a with ⟨⟩; rfl
      | inr a => rcases a with ⟨⟩; rfl)

namespace GrammarAxiom

/-- Concrete extension axiom set $\{\mathrm{D}_a, \mathrm{4}_a\}$ for the forward character
`a = .inl ()` of `EwaldAlphabet`. -/
def d4Forward : Set (GrammarAxiom EwaldAlphabet) :=
  {serial (.inl ()), four (.inl ())}

/-- The six-world model `SetRel.finThreeBoolRel` satisfies both seriality $\mathrm{D}_a$ and
transitivity $\mathrm{4}_a$ (`d4Forward`). -/
theorem satisfiesAxioms_finThreeBoolRel :
    SatisfiesAxioms d4Forward SetRel.finThreeBoolRel := by
  intro ax hax
  rcases hax with rfl | rfl
  · intro w
    refine ⟨(2, false), ?_⟩
    simp only [SetRel.mem_finThreeBoolRel_inl, Fin.lt_def, Fin.ext_iff]
    rcases w.1 with ⟨_ | _ | _ | k, hk⟩
    · exact Or.inl (by change (0 : ℕ) < 2; omega)
    · exact Or.inl (by change (1 : ℕ) < 2; omega)
    · exact Or.inr ⟨rfl, trivial⟩
    · exact absurd hk (by omega)
  · refine (frameCond_four_iff SetRel.finThreeBoolRel (.inl ())).mpr ?_
    intro w v u hwv hvu
    simp only [SetRel.mem_finThreeBoolRel_inl, Fin.lt_def, Fin.ext_iff] at hwv hvu ⊢
    omega

end GrammarAxiom

namespace GrammarFormula

/-- Persistent valuation on `Fin 3 × Bool` holding at worlds with positive `Fin 3` stage or
`true` Boolean coordinate. -/
def finThreeBoolVal {P : Type v} : P → UpperSet (Fin 3 × Bool) :=
  fun _ ↦ ⟨{w | 0 < w.1 ∨ w.2 = true}, fun a b hab ha ↦ by
    rcases ha with hpos | htrue
    · exact Or.inl (lt_of_lt_of_le hpos hab.1)
    · exact Or.inr ((htrue ▸ hab.2) rfl)⟩

/-- Membership in `GrammarFormula.finThreeBoolVal`. -/
@[simp, grind =] lemma mem_finThreeBoolVal_iff {P : Type v} (p : P) (w : Fin 3 × Bool) :
    w ∈ finThreeBoolVal (P := P) p ↔ 0 < w.1 ∨ w.2 = true := Iff.rfl

/-- Intended-domain witness: in $\mathsf{IK_m}(\mathrm{Ewald}, \{\mathrm{D}_a, \mathrm{4}_a\})$,
both $\mathrm{D}_a$ and $\mathrm{4}_a$ are theorems while $\mathrm{T}_a$, $\mathrm{B}_a$,
$\mathrm{D}_{\overline{a}}$, and excluded middle are non-theorems. -/
theorem d4Forward_separations {P : Type v} (p : P) :
    Theorem GrammarAxiom.d4Forward ((GrammarAxiom.serial (.inl ())).formula (var p)) ∧
    Theorem GrammarAxiom.d4Forward ((GrammarAxiom.four (.inl ())).formula (var p)) ∧
    ¬ Theorem GrammarAxiom.d4Forward ((GrammarAxiom.T (.inl ())).formula (var p)) ∧
    ¬ Theorem GrammarAxiom.d4Forward ((GrammarAxiom.B (.inl ())).formula (var p)) ∧
    ¬ Theorem GrammarAxiom.d4Forward
        ((GrammarAxiom.serial (.inr ())).formula (top : GrammarFormula EwaldAlphabet P)) ∧
    ¬ Theorem GrammarAxiom.d4Forward ((var p).or (var p).neg) := by
  refine ⟨.axExt (Or.inl rfl) (var p), .axExt (Or.inr rfl) (var p), ?_, ?_, ?_, ?_⟩
  · intro hT
    have h := hT.validInModel SetRel.finThreeBoolRel GrammarAxiom.satisfiesAxioms_finThreeBoolRel
      (finThreeBoolVal (P := P)) (0, false)
    have hbox : Forces SetRel.finThreeBoolRel (finThreeBoolVal (P := P)) (0, false)
        (box (.inl ()) (var p)) := by
      intro w' v' _ hw'v'
      simp only [SetRel.mem_finThreeBoolRel_inl, Fin.lt_def, Fin.ext_iff] at hw'v'
      simp only [forces_var, mem_finThreeBoolVal_iff, Fin.lt_def]
      omega
    have hp : ((0, false) : Fin 3 × Bool) ∈ finThreeBoolVal (P := P) p := h.2 le_rfl hbox
    simp only [mem_finThreeBoolVal_iff, Fin.lt_def] at hp
    rcases hp with hlt | hb
    · omega
    · cases hb
  · intro hB
    have h := hB.validInModel SetRel.finThreeBoolRel GrammarAxiom.satisfiesAxioms_finThreeBoolRel
      (finThreeBoolVal (P := P)) (1, false)
    have hbox : Forces SetRel.finThreeBoolRel (finThreeBoolVal (P := P)) (1, false)
        (box (.inl ()) (var p)) := by
      intro w' v' hww' hw'v'
      have h1 : (1 : ℕ) ≤ w'.1.1 := hww'.1
      simp only [SetRel.mem_finThreeBoolRel_inl, Fin.lt_def, Fin.ext_iff] at hw'v'
      simp only [forces_var, mem_finThreeBoolVal_iff, Fin.lt_def]
      omega
    have hbox_conv := h.2 le_rfl hbox
    have hs0 : ((0, false) : Fin 3 × Bool) ∈ finThreeBoolVal (P := P) p :=
      hbox_conv le_rfl (show (((1, false), (0, false)) : (Fin 3 × Bool) × (Fin 3 × Bool)) ∈
        SetRel.finThreeBoolRel (Converse.conv (.inl ())) by
          simp only [Converse.conv_inl, SetRel.mem_finThreeBoolRel_inr, Fin.lt_def]; omega)
    simp only [mem_finThreeBoolVal_iff, Fin.lt_def] at hs0
    rcases hs0 with hlt | hb
    · omega
    · cases hb
  · intro hD
    have h := hD.validInModel SetRel.finThreeBoolRel GrammarAxiom.satisfiesAxioms_finThreeBoolRel
      (finThreeBoolVal (P := P)) (0, false)
    have hdia : Forces SetRel.finThreeBoolRel (finThreeBoolVal (P := P)) (0, false)
        (dia (.inr ()) (top : GrammarFormula EwaldAlphabet P)) := by
      apply h le_rfl
      intro _ _ _ _
      simp
    rcases hdia with ⟨v, hv, _⟩
    simp only [SetRel.mem_finThreeBoolRel_inr, Fin.lt_def, Fin.ext_iff] at hv
    omega
  · intro hEM
    have h := hEM.validInModel SetRel.finThreeBoolRel GrammarAxiom.satisfiesAxioms_finThreeBoolRel
      (finThreeBoolVal (P := P)) (0, false)
    simp only [forces_or, forces_var, mem_finThreeBoolVal_iff, Fin.lt_def, forces_neg] at h
    rcases h with (hlt | hb) | h2
    · omega
    · cases hb
    · have hle : ((0, false) : Fin 3 × Bool) ≤ (0, true) := ⟨le_rfl, Bool.false_le true⟩
      exact absurd (h2 hle (Or.inr rfl)) (by simp)

end GrammarFormula

end Papers.arxiv_2110_00798

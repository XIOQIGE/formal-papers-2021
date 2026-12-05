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

public import Papers.arxiv_2110_00798.Calculus
public import Papers.arxiv_2110_00798.Semantics

/-!
# Soundness, Global Consistency, and Non-Derivability Separations

Section 3 soundness theorem (`\label{thm:sound-ikma}`) for Tim S. Lyon, *A Framework for
Intuitionistic Grammar Logics* (`arXiv:2110.00798`, `body-2.tex`):

- Every theorem of $\mathsf{HIK_m}(\Sigma, \mathcal{A})$ is globally true on every bi-relational
  $(\Sigma, \mathcal{A})$-model (`GrammarFormula.Theorem.validInModel`) and hence $(\Sigma,
  \mathcal{A})$-valid (`GrammarFormula.Theorem.validInExt`).
- Every derivability judgment $\mathscr{A} \vdash_{\mathcal{A}}^{\Sigma} A$ is semantically
  entailed (`GrammarFormula.Derives.entailsInExt`, `\label{thm:sound-ikma}`).
- Consistency of every extension $\mathsf{HIK_m}(\Sigma, \mathcal{A})$ via the universal
  single-world model `SetRel.unitRel` (`GrammarFormula.Theorem.not_bot`,
  `GrammarFormula.consistentPair_empty`, `GrammarFormula.consistentPair_empty_bot`,
  `GrammarFormula.exists_saturatedPair`), guaranteeing non-emptiness of the canonical world carrier.
- Non-derivability separations on `EwaldAlphabet` via the four-world `Bool × Bool` model
  (`GrammarFormula.not_theorem_empty_em`, `GrammarFormula.not_theorem_empty_T`,
  `GrammarFormula.not_theorem_empty_serial`).

## Main declarations

- `GrammarFormula.Theorem.validInModel`, `GrammarFormula.Theorem.validInExt`,
  `GrammarFormula.Derives.entailsInExt`.
- `GrammarFormula.Theorem.not_bot`, `GrammarFormula.consistentPair_empty`,
  `GrammarFormula.consistentPair_empty_bot`, `GrammarFormula.exists_saturatedPair`.
- `GrammarFormula.not_theorem_empty_em`, `GrammarFormula.not_theorem_empty_T`,
  `GrammarFormula.not_theorem_empty_serial`.

## Source correspondence

- `body-2.tex` (`\label{thm:sound-ikma}`, lines 8–14):
  `GrammarFormula.Theorem.validInExt`, `GrammarFormula.Derives.entailsInExt`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2110_00798

namespace GrammarFormula

section Soundness
variable {α : Type u} [Converse α] {P : Type v}

/-- Model soundness: every theorem of `Theorem 𝒜` is globally true on every bi-relational
`(α, 𝒜)`-model `(W, ≤, R, V)`. -/
theorem Theorem.validInModel {𝒜 : Set (GrammarAxiom α)} {φ : GrammarFormula α P}
    (h : Theorem 𝒜 φ) {W : Type w} [Preorder W] (R : α → SetRel W W) [IsBiRelational R]
    (hsat : GrammarAxiom.SatisfiesAxioms 𝒜 R) (V : P → UpperSet W) :
    ValidInModel R V φ := by
  induction h with
  | mp _ _ ih₁ ih₂ => exact fun w ↦ ih₁ w le_rfl (ih₂ w)
  | nec x _ ih => exact fun _ _ v' _ _ ↦ ih v'
  | axI1 φ ψ => exact fun _ w₁ _ hφ w₂ hw₁₂ _ ↦ hφ.mono hw₁₂
  | axI2 φ ψ χ =>
    exact fun _ w₁ _ h₁ w₂ hw₁₂ h₂ w₃ hw₂₃ h₃ ↦ h₁ (hw₁₂.trans hw₂₃) h₃ le_rfl (h₂ hw₂₃ h₃)
  | axC1 φ ψ => exact fun _ _ _ h ↦ h.1
  | axC2 φ ψ => exact fun _ _ _ h ↦ h.2
  | axC3 φ ψ => exact fun _ w₁ _ hφ w₂ hw₁₂ hψ ↦ ⟨hφ.mono hw₁₂, hψ⟩
  | axD1 φ ψ => exact fun _ _ _ h ↦ Or.inl h
  | axD2 φ ψ => exact fun _ _ _ h ↦ Or.inr h
  | axD3 φ ψ χ =>
    exact fun _ w₁ _ h₁ w₂ hw₁₂ h₂ w₃ hw₂₃ h₃ ↦
      h₃.elim (fun hφ ↦ h₁ (hw₁₂.trans hw₂₃) hφ) (fun hψ ↦ h₂ hw₂₃ hψ)
  | axEFQ φ => exact fun _ _ _ h ↦ False.elim h
  | axA1 x φ ψ =>
    exact fun _ w₁ _ h₁ w₂ hw₁₂ h₂ w₃ v₃ hw₂₃ hw₃v₃ ↦
      h₁ (hw₁₂.trans hw₂₃) hw₃v₃ le_rfl (h₂ hw₂₃ hw₃v₃)
  | axA2 x φ ψ =>
    refine fun _ ↦ ⟨fun w₁ _ h ↦ ⟨fun w₂ v₂ hw₁₂ hw₂v₂ ↦ (h hw₁₂ hw₂v₂).1,
      fun w₂ v₂ hw₁₂ hw₂v₂ ↦ (h hw₁₂ hw₂v₂).2⟩,
      fun w₁ _ ⟨h₁, h₂⟩ w₂ v₂ hw₁₂ hw₂v₂ ↦ ⟨h₁ hw₁₂ hw₂v₂, h₂ hw₁₂ hw₂v₂⟩⟩
  | axA3 x φ ψ =>
    refine fun _ ↦ ⟨fun w₁ _ ⟨v, hw₁v, hv⟩ ↦
      hv.imp (fun hφ ↦ ⟨v, hw₁v, hφ⟩) (fun hψ ↦ ⟨v, hw₁v, hψ⟩),
      fun w₁ _ h ↦ h.elim (fun ⟨v, hw₁v, hφ⟩ ↦ ⟨v, hw₁v, Or.inl hφ⟩)
        (fun ⟨v, hw₁v, hψ⟩ ↦ ⟨v, hw₁v, Or.inr hψ⟩)⟩
  | axA4 x φ ψ =>
    exact fun _ w₁ _ h₁ w₂ hw₁₂ ⟨v, hw₂v, hvφ⟩ ↦ ⟨v, hw₂v, h₁ hw₁₂ hw₂v le_rfl hvφ⟩
  | axA5 x φ ψ =>
    exact fun _ w₁ _ ⟨hbox, v, hw₁v, hvψ⟩ ↦ ⟨v, hw₁v, hbox le_rfl hw₁v, hvψ⟩
  | axA6 x => exact fun _ _ _ ⟨_, _, hbot⟩ ↦ hbot
  | axA7 x φ =>
    refine fun _ ↦ ⟨fun w₁ _ hφ w₂ v₂ hw₁₂ hw₂v₂ ↦
      ⟨w₂, IsBiRelational.f3.mp hw₂v₂, hφ.mono hw₁₂⟩,
      fun w₁ _ ⟨v, hw₁v, hvbox⟩ ↦ hvbox le_rfl (IsBiRelational.f3.mp hw₁v)⟩
  | axA8 x φ ψ =>
    intro _ w₁ _ h w₂ v₂ hw₁₂ hw₂v₂ v₃ hv₂₃ hv₃φ
    obtain ⟨w₃, hw₂₃, hw₃v₃⟩ := IsBiRelational.f1 hw₂v₂ hv₂₃
    exact h (hw₁₂.trans hw₂₃) ⟨v₃, hw₃v₃, hv₃φ⟩ le_rfl hw₃v₃
  | axA9 x φ ψ =>
    intro _ w₁ _ ⟨v₁, hw₁v₁, hv₁imp⟩ w₂ hw₁₂ hbox
    obtain ⟨v₂, hw₂v₂, hv₁₂⟩ := IsBiRelational.f2 hw₁₂ hw₁v₁
    exact ⟨v₂, hw₂v₂, hv₁imp hv₁₂ (hbox le_rfl hw₂v₂)⟩
  | axExt hax φ =>
    rename_i ax
    have hfc := hsat ax hax
    cases ax with
    | serial x =>
      intro _ w₁ _ hbox
      obtain ⟨v, hw₁v⟩ := hfc w₁
      exact ⟨v, hw₁v, hbox le_rfl hw₁v⟩
    | ipa xs x =>
      refine fun _ ↦ ⟨fun w₁ _ hdia ↦ ?_, fun w₁ _ hbox ↦ ?_⟩
      · obtain ⟨u, hchain, hu⟩ := (forces_diaSeq R V w₁ xs φ).mp hdia
        exact ⟨u, hfc w₁ u hchain, hu⟩
      · refine (forces_boxSeq R V w₁ xs φ).mpr fun w' u hww' hchain ↦ ?_
        exact hbox hww' (hfc w' u hchain)

/-- Theorem soundness: every theorem of `Theorem 𝒜` is `(α, 𝒜)`-valid in every world
universe `Type w`. -/
theorem Theorem.validInExt {𝒜 : Set (GrammarAxiom α)} {φ : GrammarFormula α P}
    (h : Theorem 𝒜 φ) : ValidInExt.{u, v, w} 𝒜 φ :=
  fun _ _ _ R _ hsat V ↦ h.validInModel R hsat V

/-- Soundness (`\label{thm:sound-ikma}`): syntactic derivability `Derives 𝒜 Γ φ` implies
semantic entailment `EntailsInExt 𝒜 Γ φ` in every world universe `Type w`. -/
theorem Derives.entailsInExt {𝒜 : Set (GrammarAxiom α)} {Γ : Set (GrammarFormula α P)}
    {φ : GrammarFormula α P} (h : Derives 𝒜 Γ φ) : EntailsInExt.{u, v, w} 𝒜 Γ φ := by
  rcases h with ⟨L, hL, hthm⟩
  intro W _ _ R _ hsat V w₀ hΓ
  have hvalid := hthm.validInModel R hsat V w₀ le_rfl
  exact hvalid ((forces_conjList R V w₀ L).mpr fun ψ hψ ↦ hΓ ψ (hL ψ hψ))

end Soundness

/-! ### Global Consistency and Syntactic Separations -/

section ConsistencyAndSeparations
variable {α : Type u} [Converse α] {P : Type v}

/-- Falsum `bot` is never a theorem in any extension `Theorem 𝒜`, witnessed by the universal
single-world model `SetRel.unitRel α`. -/
theorem Theorem.not_bot (𝒜 : Set (GrammarAxiom α)) :
    ¬ Theorem 𝒜 (bot : GrammarFormula α P) := by
  intro hbot
  exact hbot.validInModel (SetRel.unitRel α)
    (GrammarAxiom.satisfiesAxioms_unitRel α 𝒜) (fun _ ↦ ⊥) ()

/-- The empty pair `(∅, ∅)` is consistent in every extension `𝒜`. -/
theorem consistentPair_empty (𝒜 : Set (GrammarAxiom α)) :
    ConsistentPair 𝒜 (∅ : Set (GrammarFormula α P)) ∅ := by
  intro A₀ B₀ hA₀ hB₀ hthm
  have hAempty : A₀ = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hA₀)
  have hBempty : B₀ = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hB₀)
  subst hAempty hBempty
  rw [conjFinset_empty, disjFinset_empty] at hthm
  exact Theorem.not_bot 𝒜 (.mp hthm Theorem.top)

/-- The pair `(∅, {bot})` is consistent in every extension `𝒜`. -/
theorem consistentPair_empty_bot (𝒜 : Set (GrammarAxiom α)) :
    ConsistentPair 𝒜 (∅ : Set (GrammarFormula α P)) {bot} := by
  intro A₀ B₀ hA₀ hB₀ hthm
  have hAempty : A₀ = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hA₀)
  subst hAempty
  rw [conjFinset_empty] at hthm
  have hdisj : Theorem 𝒜 ((disjFinset B₀).imp bot) :=
    Theorem.disjFinset_imp_of_forall fun ψ hψ ↦ by
      rw [Set.mem_singleton_iff.mp (hB₀ (Finset.mem_coe.mpr hψ))]
      exact Theorem.imp_refl bot
  exact Theorem.not_bot 𝒜 (.mp hdisj (.mp hthm Theorem.top))

/-- Every extension `𝒜` admits at least one saturated pair `(Γ, Δ)`. -/
theorem exists_saturatedPair (𝒜 : Set (GrammarAxiom α)) :
    ∃ Γ Δ : Set (GrammarFormula α P), SaturatedPair 𝒜 Γ Δ := by
  obtain ⟨Γ, Δ, _, _, hsat⟩ := (consistentPair_empty 𝒜).exists_saturatedPair_superset
  exact ⟨Γ, Δ, hsat⟩

/-- Classical excluded middle `var p ∨ ~var p` is not provable in the base logic over
`EwaldAlphabet`. -/
theorem not_theorem_empty_em (p : P) :
    ¬ Theorem (∅ : Set (GrammarAxiom EwaldAlphabet)) ((var p).or (var p).neg) :=
  fun h ↦ not_validInExt_empty_em p (Theorem.validInExt h)

/-- Reflexivity schema $\mathrm{T}_{\mathrm{inl}()}$ is not provable in the base logic over
`EwaldAlphabet`. -/
theorem not_theorem_empty_T (p : P) :
    ¬ Theorem (∅ : Set (GrammarAxiom EwaldAlphabet))
      ((GrammarAxiom.T (.inl ())).formula (var p)) :=
  fun h ↦ not_validInExt_empty_T p (Theorem.validInExt h)

/-- Seriality schema $\mathrm{D}_{\mathrm{inr}()}$ is not provable in the base logic over
`EwaldAlphabet`. -/
theorem not_theorem_empty_serial :
    ¬ Theorem (∅ : Set (GrammarAxiom EwaldAlphabet))
      ((GrammarAxiom.serial (.inr ())).formula (top : GrammarFormula EwaldAlphabet P)) :=
  fun h ↦ not_validInExt_empty_serial (Theorem.validInExt h)

end ConsistencyAndSeparations

end GrammarFormula

end Papers.arxiv_2110_00798

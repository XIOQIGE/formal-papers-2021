module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alrubyli, Yazeed, "Natural Deduction
   Calculus for First-Order Logic", arXiv:2108.06015 (v1), https://arxiv.org/abs/2108.06015.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06015.NaturalDeduction

/-!
# Natural Deduction Calculus for First-Order Logic: Theories and One-Step Henkin Extensions

This module formalizes Definitions 3.1–3.3 and Lemma 3.3 of Section 3.2 (Completeness) of Yazeed
Alrubyli, *Natural Deduction Calculus for First-Order Logic* (`arXiv:2108.06015v1`), establishing
syntactic consistency, deductive closure, Henkin witnesses, conservative extensions, the one-step
witness extension $T^*$, and the purely syntactic proof that $T^*$ is conservative over $T$:

## Main declarations

- **Syntactic consistency**: `Papers.arxiv_2108_06015.IsConsistent`,
  `Papers.arxiv_2108_06015.IsConsistent.mono`.
- **Definition 3.1**: deductively closed theories (`IsDeductivelyClosedTheory`), deductive closure
  (`deductiveClosure`), axiom sets (`IsAxiomSet`), Henkin witness sentences
  (`henkinWitnessSentence`), Henkin witnesses (`IsHenkinWitness`), and Henkin theories
  (`IsHenkinTheory`).
- **Definition 3.2**: theory extensions (`IsTheoryExtension`, `IsLanguageExtension`) and
  conservative extensions (`IsConservativeExtension`), including transitivity
  (`IsConservativeExtension.comp`) and the $T' \cap L = T$ characterization for deductively closed
  theories (`isConservativeExtension_iff_preimage_eq`).
- **Definition 3.3**: the one-step witness extension language $L^*$ (`StarLanguage`) adding a
  witness constant $c_\varphi$ for each existential sentence $\exists x\,\varphi(x)$ of $L$, the
  extended axiom set (`starAxiomSet`), and the theory $T^*$ (`starTheory`).
- **Lemma 3.3**: $T^*$ is conservative over $T$ (`isConservativeExtension_starTheory`), proved
  purely syntactically via Part (a) steps (1)–(7) (`lemma3_3a_step1` through `lemma3_3a_step7`,
  `ndProvable_of_insert_fresh_witnessAxiom`) and Part (b) finite induction over witness axioms
  (`ndProvable_union_finset_witnessAxiom_iff`, `ndProvable_starAxiomSet_iff`).

## Source correspondence

- `10593301.tex` (`arXiv:2108.06015v1`):
  - Section 3.2, Definition 3.1 (lines 849–853): `IsDeductivelyClosedTheory`, `deductiveClosure`,
    `IsAxiomSet`, `henkinWitnessSentence`, `IsHenkinWitness`, `IsHenkinTheory`.
  - Section 3.2, Definition 3.2 (lines 858–862): `IsTheoryExtension`, `IsLanguageExtension`,
    `IsConservativeExtension`, `isConservativeExtension_iff_preimage_eq`.
  - Section 3.2, Definition 3.3 (lines 864–866): `WitnessIndex`, `StarLanguage`, `starLHom`,
    `witnessConstant`, `witnessAxiom`, `starAxiomSet`, `starTheory`.
  - Section 3.2, Lemma 3.3 (lines 873–891): `lemma3_3a_step1`, `lemma3_3a_step2`,
    `lemma3_3a_step3`, `lemma3_3a_step4`, `lemma3_3a_step5`, `lemma3_3a_step6`,
    `lemma3_3a_step7`, `ndProvable_of_insert_fresh_witnessAxiom`,
    `ndProvable_union_finset_witnessAxiom_iff`, `ndProvable_starAxiomSet_iff`,
    `isConservativeExtension_starTheory`, `preimage_starTheory_eq`.

## Formalization Notes

None.
-/

@[expose] public section

universe u u' u'' v v' v'' w w₁ w₂

namespace Papers.arxiv_2108_06015

open FirstOrder FirstOrder.Language

/-! ### 1. Language Homomorphism Functoriality Helpers and Syntactic Consistency -/

section LHomHelpers

variable {L : Language.{u, v}} {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
  {L₃ : Language.{u'', v''}}

theorem lhom_comp_onTerm (ι₂ : L₂ →ᴸ L₃) (ι₁ : L₁ →ᴸ L₂) {α : Type*} (t : L₁.Term α) :
    (ι₂.comp ι₁).onTerm t = ι₂.onTerm (ι₁.onTerm t) :=
  congrFun (LHom.comp_onTerm ι₂ ι₁) t

theorem lhom_comp_onBoundedFormula (ι₂ : L₂ →ᴸ L₃) (ι₁ : L₁ →ᴸ L₂) {α : Type*} {n : ℕ}
    (φ : L₁.BoundedFormula α n) :
    (ι₂.comp ι₁).onBoundedFormula φ = ι₂.onBoundedFormula (ι₁.onBoundedFormula φ) :=
  congrFun (LHom.comp_onBoundedFormula ι₂ ι₁) φ

theorem lhom_comp_onSentence (ι₂ : L₂ →ᴸ L₃) (ι₁ : L₁ →ᴸ L₂) (σ : L₁.Sentence) :
    (ι₂.comp ι₁).onSentence σ = ι₂.onSentence (ι₁.onSentence σ) :=
  lhom_comp_onBoundedFormula ι₂ ι₁ σ

theorem lhom_id_onSentence (σ : L.Sentence) :
    (LHom.id L).onSentence σ = σ :=
  congrFun LHom.id_onBoundedFormula σ

theorem lhom_comp_onTheory (ι₂ : L₂ →ᴸ L₃) (ι₁ : L₁ →ᴸ L₂) (T : L₁.Theory) :
    (ι₂.comp ι₁).onTheory T = ι₂.onTheory (ι₁.onTheory T) := by
  ext σ
  simp only [LHom.onTheory, Set.mem_image]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨ι₁.onSentence τ, ⟨τ, hτ, rfl⟩, (lhom_comp_onSentence ι₂ ι₁ τ).symm⟩
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨τ, hτ, lhom_comp_onSentence ι₂ ι₁ τ⟩

theorem lhom_id_onTheory (T : L.Theory) :
    (LHom.id L).onTheory T = T := by
  ext σ
  simp [LHom.onTheory, lhom_id_onSentence]

theorem lhom_onFormula_substLast (ι : L₁ →ᴸ L₂) {m : ℕ} (φ : L₁.BoundedFormula Empty (m + 1))
    (u : L₁.Term (Empty ⊕ Fin m)) :
    ι.onBoundedFormula (φ.substIdxLast u) = (ι.onBoundedFormula φ).substIdxLast (ι.onTerm u) := by
  have h1 := ConstToVarMap.onFormula_substLast (ConstToVarMap.ofLHom ι) φ u
  rw [ConstToVarMap.ofLHom_onFormula, ConstToVarMap.ofLHom_onFormula] at h1
  have h1' := congrArg (BoundedFormula.castLE (Nat.zero_add m).le) h1
  rw [BoundedFormula.castLE_castLE, BoundedFormula.castLE_rfl] at h1'
  rw [h1']
  have htr : ∀ (a b : ℕ) (hab : a = b) (θ : L₂.BoundedFormula Empty (a + 1))
      (w : L₂.Term (Empty ⊕ Fin a)),
      (θ.substIdx (le_rfl : a ≤ a) w).castLE hab.le =
        (θ.castLE (by omega)).substIdx (le_rfl : b ≤ b)
          (w.relabel (Sum.map id (Fin.castLE hab.le))) := by
    intro a b hab θ w; subst hab; simp
  have hterm : ((ConstToVarMap.ofLHom ι).onTerm u).relabel
      (Sum.map id (Fin.castLE (Nat.zero_add m).le)) = ι.onTerm u := by
    rw [ConstToVarMap.ofLHom_onTerm, Term.relabel_relabel]
    have hcomp :
        (Sum.map (id : Empty → Empty) (Fin.castLE (Nat.zero_add m).le)) ∘
          (Sum.map (id : Empty → Empty) (Fin.natAdd 0)) = id := by
      funext x; rcases x with e | i; · exact e.elim
      simp [Fin.ext_iff]
    rw [hcomp, Term.relabel_id]
  simpa [BoundedFormula.substIdxLast_def, hterm] using
    htr (0 + m) m (Nat.zero_add m)
      ((ι.onBoundedFormula φ).castLE (Nat.zero_add (m + 1)).ge)
      ((ConstToVarMap.ofLHom ι).onTerm u)

end LHomHelpers

section SyntacticConsistency

variable {L : Language.{u, v}}

/-- A first-order theory (set of sentences) $\Gamma$ is syntactically consistent in the natural
deduction calculus if $\Gamma \nvdash \bot$. -/
def IsConsistent (Γ : L.Theory) : Prop :=
  ¬ NDProvable Γ (⊥ : L.Sentence)

/-- Definitional unfolding of `IsConsistent`. -/
theorem isConsistent_def (Γ : L.Theory) :
    IsConsistent Γ = ¬ NDProvable Γ (⊥ : L.Sentence) := rfl

/-- A subset of a consistent theory is consistent. -/
theorem IsConsistent.mono {Γ Δ : L.Theory} (hΔ : IsConsistent Δ) (hsub : Γ ⊆ Δ) :
    IsConsistent Γ :=
  fun hbot ↦ hΔ (hbot.mono hsub)

end SyntacticConsistency

/-! ### 2. Definition 3.1: Deductively Closed Theories, Axiom Sets, and Henkin Theories -/

section Definition3_1

variable {L : Language.{u, v}}

/-- **Definition 3.1(i)**: A theory $T$ is closed under derivability if $T \vdash \varphi \to
\varphi \in T$ for every sentence $\varphi$. -/
def IsDeductivelyClosedTheory (T : L.Theory) : Prop :=
  ∀ φ : L.Sentence, NDProvable T φ → φ ∈ T

/-- Definitional unfolding of `IsDeductivelyClosedTheory`. -/
theorem isDeductivelyClosedTheory_def (T : L.Theory) :
    IsDeductivelyClosedTheory T = (∀ φ : L.Sentence, NDProvable T φ → φ ∈ T) := rfl

/-- For a deductively closed theory $T$, membership $\varphi \in T$ is equivalent to derivability
$T \vdash \varphi$. -/
theorem IsDeductivelyClosedTheory.mem_iff_ndProvable {T : L.Theory}
    (hT : IsDeductivelyClosedTheory T) (φ : L.Sentence) :
    φ ∈ T ↔ NDProvable T φ :=
  ⟨fun h ↦ .premise h, hT φ⟩

/-- The deductive closure $\{\varphi \mid \Gamma \vdash \varphi\}$ of a set of sentences
$\Gamma$. -/
def deductiveClosure (Γ : L.Theory) : L.Theory :=
  { φ : L.Sentence | NDProvable Γ φ }

/-- Definitional unfolding of `deductiveClosure`. -/
theorem deductiveClosure_def (Γ : L.Theory) :
    deductiveClosure Γ = { φ : L.Sentence | NDProvable Γ φ } := rfl

@[simp]
theorem mem_deductiveClosure_iff (Γ : L.Theory) (φ : L.Sentence) :
    φ ∈ deductiveClosure Γ ↔ NDProvable Γ φ := Iff.rfl

/-- Every set of sentences is contained in its deductive closure. -/
theorem subset_deductiveClosure (Γ : L.Theory) : Γ ⊆ deductiveClosure Γ :=
  fun _ h ↦ .premise h

/-- Monotonicity of `deductiveClosure`. -/
theorem deductiveClosure_mono {Γ Δ : L.Theory} (h : Γ ⊆ Δ) :
    deductiveClosure Γ ⊆ deductiveClosure Δ :=
  fun _ hφ ↦ hφ.mono h

/-- Derivability from `deductiveClosure Γ` is equivalent to derivability from `Γ`. -/
@[simp]
theorem ndProvable_deductiveClosure_iff (Γ : L.Theory) (φ : L.Sentence) :
    NDProvable (deductiveClosure Γ) φ ↔ NDProvable Γ φ :=
  ⟨fun h ↦ h.of_forall_provable fun _ hψ ↦ hψ, fun h ↦ h.mono (subset_deductiveClosure Γ)⟩

/-- Consistency of `deductiveClosure Γ` is equivalent to consistency of `Γ`. -/
@[simp]
theorem isConsistent_deductiveClosure_iff (Γ : L.Theory) :
    IsConsistent (deductiveClosure Γ) ↔ IsConsistent Γ :=
  not_congr (ndProvable_deductiveClosure_iff Γ ⊥)

/-- The deductive closure of any set of sentences is deductively closed. -/
theorem isDeductivelyClosedTheory_deductiveClosure (Γ : L.Theory) :
    IsDeductivelyClosedTheory (deductiveClosure Γ) :=
  fun φ h ↦ (ndProvable_deductiveClosure_iff Γ φ).1 h

/-- A theory $T$ is deductively closed if and only if $T = \mathrm{deductiveClosure}(T)$. -/
theorem isDeductivelyClosedTheory_iff_deductiveClosure_eq (T : L.Theory) :
    IsDeductivelyClosedTheory T ↔ deductiveClosure T = T := by
  constructor
  · intro hT; ext φ; exact (hT.mem_iff_ndProvable φ).symm
  · intro heq φ hφ; rw [← heq]; exact hφ

/-- **Definition 3.1(ii)**: A set $\Gamma$ such that $T = \{\varphi \mid \Gamma \vdash \varphi\}$
is called an axiom set of theory $T$. -/
def IsAxiomSet (Γ T : L.Theory) : Prop :=
  T = deductiveClosure Γ

/-- Definitional unfolding of `IsAxiomSet`. -/
theorem isAxiomSet_def (Γ T : L.Theory) :
    IsAxiomSet Γ T = (T = { φ : L.Sentence | NDProvable Γ φ }) := rfl

/-- Every set of sentences $\Gamma$ is an axiom set of its deductive closure. -/
theorem isAxiomSet_deductiveClosure (Γ : L.Theory) :
    IsAxiomSet Γ (deductiveClosure Γ) := rfl

/-- If $\Gamma$ is an axiom set of $T$, then $T$ is deductively closed. -/
theorem IsAxiomSet.isDeductivelyClosedTheory {Γ T : L.Theory} (h : IsAxiomSet Γ T) :
    IsDeductivelyClosedTheory T := by
  rw [h]; exact isDeductivelyClosedTheory_deductiveClosure Γ

/-- A constant $c \in L.\mathrm{Constants}$ viewed as a closed term at bound-variable level $0$. -/
def constTerm0 (c : L.Constants) : L.Term (Empty ⊕ Fin 0) :=
  Term.func (l := 0) c ![]

/-- Definitional unfolding of `constTerm0`. -/
theorem constTerm0_def (c : L.Constants) :
    constTerm0 c = (Term.func (l := 0) c ![] : L.Term (Empty ⊕ Fin 0)) := rfl

@[simp]
theorem realize_constTerm0 {M : Type*} [L.Structure M] (c : L.Constants)
    (v : Empty ⊕ Fin 0 → M) :
    (constTerm0 c).realize v = (c : M) := by
  simp only [constTerm0, Term.realize_func]
  exact congrArg (Structure.funMap c) (Subsingleton.elim _ _)

/-- The Henkin witness sentence $\exists x\,\varphi(x) \to \varphi(c)$ associated to a
1-variable formula $\varphi(x)$ and a constant $c$. -/
def henkinWitnessSentence (φ : L.BoundedFormula Empty 1) (c : L.Constants) : L.Sentence :=
  φ.ex ⟹ φ.substIdxLast (constTerm0 c)

/-- Definitional unfolding of `henkinWitnessSentence`. -/
theorem henkinWitnessSentence_def (φ : L.BoundedFormula Empty 1) (c : L.Constants) :
    henkinWitnessSentence φ c = (φ.ex ⟹ φ.substIdxLast (constTerm0 c)) := rfl

theorem lhom_onSentence_henkinWitness {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (ι : L₁ →ᴸ L₂) (φ : L₁.BoundedFormula Empty 1) (c : L₁.Constants) :
    ι.onSentence (henkinWitnessSentence φ c) =
      henkinWitnessSentence (ι.onBoundedFormula φ) (ι.onFunction c) := by
  change (ι.onBoundedFormula φ).ex ⟹ ι.onBoundedFormula (φ.substIdxLast (constTerm0 c)) = _
  rw [lhom_onFormula_substLast]
  have hc : ι.onTerm (constTerm0 c) = constTerm0 (ι.onFunction c) := by
    simp only [constTerm0, LHom.onTerm]
    congr 1; funext i; exact i.elim0
  rw [hc]; rfl

/-- **Definition 3.1(iii) (Henkin witness)**: A constant $c$ is a Henkin witness for
$\exists x\,\varphi(x)$ in theory $T$ if $\exists x\,\varphi(x) \to \varphi(c) \in T$. -/
def IsHenkinWitness (T : L.Theory) (φ : L.BoundedFormula Empty 1) (c : L.Constants) : Prop :=
  henkinWitnessSentence φ c ∈ T

/-- Definitional unfolding of `IsHenkinWitness`. -/
theorem isHenkinWitness_def (T : L.Theory) (φ : L.BoundedFormula Empty 1) (c : L.Constants) :
    IsHenkinWitness T φ c = (henkinWitnessSentence φ c ∈ T) := rfl

/-- **Definition 3.1(iii) (Henkin theory)**: A theory $T$ is a Henkin theory if for each sentence
$\exists x\,\varphi(x)$ there is a constant $c$ such that
$\exists x\,\varphi(x) \to \varphi(c) \in T$. -/
def IsHenkinTheory (T : L.Theory) : Prop :=
  ∀ φ : L.BoundedFormula Empty 1, ∃ c : L.Constants, IsHenkinWitness T φ c

/-- Definitional unfolding of `IsHenkinTheory`. -/
theorem isHenkinTheory_def (T : L.Theory) :
    IsHenkinTheory T =
      (∀ φ : L.BoundedFormula Empty 1, ∃ c : L.Constants, IsHenkinWitness T φ c) := rfl

end Definition3_1

/-! ### 3. Definition 3.2: Extensions and Conservative Extensions of Theories -/

section Definition3_2

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}

/-- **Definition 3.2(i) (Same-language theory extension)**: $T'$ is an extension of $T$ if
$T \subseteq T'$. -/
def IsTheoryExtension (T T' : L.Theory) : Prop :=
  T ⊆ T'

/-- Definitional unfolding of `IsTheoryExtension`. -/
theorem isTheoryExtension_def (T T' : L.Theory) :
    IsTheoryExtension T T' = (T ⊆ T') := rfl

/-- **Definition 3.2(i) (Cross-language theory extension)**: For a language embedding
$\iota : L \to^{\mathrm{L}} L'$, $T'$ is an extension of $T$ along $\iota$ if
$\iota(T) \subseteq T'$. -/
def IsLanguageExtension (ι : L →ᴸ L') (T : L.Theory) (T' : L'.Theory) : Prop :=
  ι.onTheory T ⊆ T'

/-- Definitional unfolding of `IsLanguageExtension`. -/
theorem isLanguageExtension_def (ι : L →ᴸ L') (T : L.Theory) (T' : L'.Theory) :
    IsLanguageExtension ι T T' = (ι.onTheory T ⊆ T') := rfl

/-- If $\iota(T) \subseteq T'$ and $T \vdash \psi$, then $T' \vdash \iota(\psi)$ (purely
syntactic translation along $\iota$). -/
theorem ndProvable_onSentence_of_isLanguageExtension {ι : L →ᴸ L'} {T : L.Theory} {T' : L'.Theory}
    (hext : IsLanguageExtension ι T T') {ψ : L.Sentence} (h : NDProvable T ψ) :
    NDProvable T' (ι.onSentence ψ) :=
  (NDProvable.mapLHom_sentence ι h).mono hext

/-- **Definition 3.2(ii) (Conservative extension)**: $T'$ in language $L'$ is a conservative
extension of $T$ in language $L$ along $\iota : L \to^{\mathrm{L}} L'$ if $T'$ extends $T$ and
every theorem of $T'$ in the language $L$ is already a theorem of $T$
($T' \vdash \iota(\varphi) \leftrightarrow T \vdash \varphi$). -/
def IsConservativeExtension (ι : L →ᴸ L') (T : L.Theory) (T' : L'.Theory) : Prop :=
  IsLanguageExtension ι T T' ∧ ∀ φ : L.Sentence, NDProvable T' (ι.onSentence φ) ↔ NDProvable T φ

/-- Definitional unfolding of `IsConservativeExtension`. -/
theorem isConservativeExtension_def (ι : L →ᴸ L') (T : L.Theory) (T' : L'.Theory) :
    IsConservativeExtension ι T T' =
      (IsLanguageExtension ι T T' ∧
        ∀ φ : L.Sentence, NDProvable T' (ι.onSentence φ) ↔ NDProvable T φ) := rfl

/-- A conservative extension preserves syntactic consistency ($T'$ is consistent iff $T$ is
consistent). -/
theorem IsConservativeExtension.isConsistent_iff {ι : L →ᴸ L'} {T : L.Theory} {T' : L'.Theory}
    (h : IsConservativeExtension ι T T') :
    IsConsistent T' ↔ IsConsistent T :=
  not_congr (h.2 ⊥)

/-- Composition (transitivity) of conservative extensions. -/
theorem IsConservativeExtension.comp {ι₁ : L →ᴸ L'} {ι₂ : L' →ᴸ L''}
    {T : L.Theory} {T' : L'.Theory} {T'' : L''.Theory}
    (h₂ : IsConservativeExtension ι₂ T' T'') (h₁ : IsConservativeExtension ι₁ T T') :
    IsConservativeExtension (ι₂.comp ι₁) T T'' := by
  refine ⟨?_, fun φ ↦ ?_⟩
  · change (ι₂.comp ι₁).onTheory T ⊆ T''
    rw [lhom_comp_onTheory]
    exact (Set.image_mono h₁.1).trans h₂.1
  · rw [lhom_comp_onSentence, h₂.2, h₁.2]

/-- For deductively closed theories $T$ and $T'$, $T'$ is a conservative extension of $T$ if and
only if $T' \cap L = T$ (formalized as $\iota.\mathrm{onSentence}^{-1}(T') = T$). -/
theorem isConservativeExtension_iff_preimage_eq (ι : L →ᴸ L') {T : L.Theory} {T' : L'.Theory}
    (hT : IsDeductivelyClosedTheory T) (hT' : IsDeductivelyClosedTheory T')
    (hext : IsLanguageExtension ι T T') :
    IsConservativeExtension ι T T' ↔ ι.onSentence ⁻¹' T' = T := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hext, fun φ ↦ ?_⟩⟩
  · ext φ
    simp only [Set.mem_preimage, hT'.mem_iff_ndProvable, hT.mem_iff_ndProvable, h.2 φ]
  · rw [← hT'.mem_iff_ndProvable, ← hT.mem_iff_ndProvable, ← h, Set.mem_preimage]

end Definition3_2

/-! ### 4. Definition 3.3: The One-Step Henkin Witness Language $L^*$ and Theory $T^*$ -/

section Definition3_3

variable {L : Language.{u, v}}

/-- Index type of witness constants added in $L^*$: one constant $c_\varphi$ for each 1-variable
formula $\varphi(x)$ (representing the closed existential sentence $\exists x\,\varphi(x)$). -/
abbrev WitnessIndex (L : Language.{u, v}) : Type (max u v) :=
  L.BoundedFormula Empty 1

/-- **Definition 3.3 ($L^*$)**: The language $L^*$ obtained from $L$ by adding a constant
$c_\varphi$ for each sentence of the form $\exists x\,\varphi(x)$ in $L$. -/
abbrev StarLanguage (L : Language.{u, v}) : Language.{max u v, v} :=
  L[[WitnessIndex L]]

/-- Canonical language embedding $\iota^* : L \to^{\mathrm{L}} L^*$. -/
abbrev starLHom (L : Language.{u, v}) : L →ᴸ StarLanguage L :=
  L.lhomWithConstants (WitnessIndex L)

/-- The witness constant $c_\varphi \in (L^*).\mathrm{Constants}$ associated to
$\varphi(x) \in L.\mathrm{BoundedFormula}\ \mathrm{Empty}\ 1$. -/
def witnessConstant (φ : L.BoundedFormula Empty 1) : (StarLanguage L).Constants :=
  Sum.inr φ

/-- The witness axiom $\exists x\,\varphi(x) \to \varphi(c_\varphi)$ in $L^*$. -/
def witnessAxiom (φ : L.BoundedFormula Empty 1) : (StarLanguage L).Sentence :=
  henkinWitnessSentence ((starLHom L).onBoundedFormula φ) (witnessConstant φ)

/-- Definitional unfolding of `witnessAxiom`. -/
theorem witnessAxiom_def (φ : L.BoundedFormula Empty 1) :
    witnessAxiom φ =
      henkinWitnessSentence ((starLHom L).onBoundedFormula φ) (witnessConstant φ) := rfl

/-- **Definition 3.3 (Axiom set of $T^*$)**:
$T \cup \{\exists x\,\varphi(x) \to \varphi(c_\varphi) \mid \exists x\,\varphi(x)\text{ closed,
with witness }c_\varphi\}$. -/
def starAxiomSet (T : L.Theory) : (StarLanguage L).Theory :=
  (starLHom L).onTheory T ∪ Set.range (witnessAxiom (L := L))

/-- Definitional unfolding of `starAxiomSet`. -/
theorem starAxiomSet_def (T : L.Theory) :
    starAxiomSet T = ((starLHom L).onTheory T ∪ Set.range (witnessAxiom (L := L))) := rfl

/-- **Definition 3.3 ($T^*$)**: The theory $T^*$ in language $L^*$ with axiom set
`starAxiomSet T`. -/
def starTheory (T : L.Theory) : (StarLanguage L).Theory :=
  deductiveClosure (starAxiomSet T)

/-- Definitional unfolding of `starTheory`. -/
theorem starTheory_def (T : L.Theory) :
    starTheory T = deductiveClosure (starAxiomSet T) := rfl

/-- `starAxiomSet T` is an axiom set of `starTheory T` in the sense of Definition 3.1(ii). -/
theorem isAxiomSet_starAxiomSet (T : L.Theory) :
    IsAxiomSet (starAxiomSet T) (starTheory T) := rfl

/-- $T^*$ is a deductively closed theory in the sense of Definition 3.1(i). -/
theorem isDeductivelyClosedTheory_starTheory (T : L.Theory) :
    IsDeductivelyClosedTheory (starTheory T) :=
  isDeductivelyClosedTheory_deductiveClosure (starAxiomSet T)

/-- $T^*$ is a language extension of $T$ along `starLHom L`. -/
theorem isLanguageExtension_starTheory (T : L.Theory) :
    IsLanguageExtension (starLHom L) T (starTheory T) :=
  Set.subset_union_left.trans (subset_deductiveClosure (starAxiomSet T))

/-- Every witness axiom $\exists x\,\varphi(x) \to \varphi(c_\varphi)$ belongs to $T^*$. -/
theorem witnessAxiom_mem_starTheory (T : L.Theory) (φ : L.BoundedFormula Empty 1) :
    witnessAxiom φ ∈ starTheory T :=
  subset_deductiveClosure (starAxiomSet T) (.inr ⟨φ, rfl⟩)

end Definition3_3

/-! ### 5. Syntactic Constant-Retraction and Language-Isomorphism Helpers -/

section SyntacticRetractions

variable {L : Language.{u, v}} {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}

/-- Mutually inverse language homomorphisms preserve deductive closure. -/
theorem isDeductivelyClosedTheory_of_iso {ι₁ : L₁ →ᴸ L₂} {ι₂ : L₂ →ᴸ L₁}
    (h₁₂ : ι₁.comp ι₂ = LHom.id L₂) (h₂₁ : ι₂.comp ι₁ = LHom.id L₁)
    {T : L₁.Theory} (hT : IsDeductivelyClosedTheory T) :
    IsDeductivelyClosedTheory (ι₁.onTheory T) := by
  intro φ hφ
  have h1 : NDProvable (ι₂.onTheory (ι₁.onTheory T)) (ι₂.onSentence φ) :=
    NDProvable.mapLHom_sentence ι₂ hφ
  rw [← lhom_comp_onTheory, h₂₁, lhom_id_onTheory] at h1
  have hmem : ι₂.onSentence φ ∈ T := hT _ h1
  have heq : ι₁.onSentence (ι₂.onSentence φ) = φ := by
    rw [← lhom_comp_onSentence, h₁₂, lhom_id_onSentence]
  exact ⟨ι₂.onSentence φ, hmem, heq⟩

/-- A language isomorphism yields a conservative extension of any theory onto its image. -/
theorem isConservativeExtension_of_iso {ι₁ : L₁ →ᴸ L₂} {ι₂ : L₂ →ᴸ L₁}
    (h₂₁ : ι₂.comp ι₁ = LHom.id L₁) (T : L₁.Theory) :
    IsConservativeExtension ι₁ T (ι₁.onTheory T) := by
  refine ⟨Set.Subset.rfl, fun φ ↦ ⟨fun h ↦ ?_, NDProvable.mapLHom_sentence ι₁⟩⟩
  have h1 : NDProvable (ι₂.onTheory (ι₁.onTheory T)) (ι₂.onSentence (ι₁.onSentence φ)) :=
    NDProvable.mapLHom_sentence ι₂ h
  rwa [← lhom_comp_onTheory, ← lhom_comp_onSentence, h₂₁, lhom_id_onTheory,
    lhom_id_onSentence] at h1

private def collapseConstantsMap (L : Language.{u, v}) (α : Type w) :
    ConstToVarMap L[[α]] L 1 where
  onConst
    | .inl c => Term.func (l := 0) c ![]
    | .inr _ => Term.var (.inr (0 : Fin 1))
  onFunc
    | .inl f => f
    | .inr e => e.elim
  onRel
    | .inl R => R
    | .inr e => e.elim

private lemma collapseConstantsMap_onTerm_lhomWithConstants (α : Type w) :
    ∀ {m : ℕ} (t : L.Term (Empty ⊕ Fin m)),
      (collapseConstantsMap L α).onTerm ((L.lhomWithConstants α).onTerm t) =
        (t.liftAt 1 0).relabel (Sum.map id (Fin.castLE (Nat.add_comm 1 m).ge)) := by
  intro m t
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp only [LHom.onTerm, ConstToVarMap.onTerm_var_inr, Term.liftAt, Term.relabel, Sum.map_inr,
      Nat.not_lt_zero, ↓reduceIte]
    congr 2; exact Fin.ext (by simp [Nat.add_comm])
  | func f ts ih =>
    rename_i l
    cases l with
    | zero =>
      simp only [LHom.onTerm, ConstToVarMap.onTerm_const, collapseConstantsMap, Term.liftAt,
        Term.relabel]
      change Term.func f _ = Term.func f _
      congr 1; funext i; exact i.elim0
    | succ l =>
      simp only [LHom.onTerm, ConstToVarMap.onTerm_func_succ, collapseConstantsMap, Term.liftAt,
        Term.relabel]
      change Term.func f _ = Term.func f _
      congr 1; funext i; exact ih i

private lemma collapseConstantsMap_onFormula_lhomWithConstants (α : Type w) :
    ∀ {m : ℕ} (φ : L.BoundedFormula Empty m),
      (collapseConstantsMap L α).onFormula ((L.lhomWithConstants α).onBoundedFormula φ) =
        (φ.liftAt 1 0).castLE (Nat.add_comm 1 m).ge := by
  intro m φ
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change BoundedFormula.equal _ _ = BoundedFormula.equal _ _
    rw [collapseConstantsMap_onTerm_lhomWithConstants,
      collapseConstantsMap_onTerm_lhomWithConstants]
  | rel R ts =>
    change BoundedFormula.rel R _ = BoundedFormula.rel R _
    congr 1; funext i; exact collapseConstantsMap_onTerm_lhomWithConstants α (ts i)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    exact congrArg₂ BoundedFormula.imp ih₁ ih₂
  | all φ ih =>
    have hall : φ.all.liftAt 1 0 = (φ.liftAt 1 0).all := by
      simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [hall]
    exact congrArg BoundedFormula.all ih

private lemma collapseConstantsMap_onSentence (α : Type w) (σ : L.Sentence) :
    (collapseConstantsMap L α).onFormula ((L.lhomWithConstants α).onSentence σ) =
      σ.liftAt 1 0 := by
  change (collapseConstantsMap L α).onFormula ((L.lhomWithConstants α).onBoundedFormula σ) = _
  simpa using collapseConstantsMap_onFormula_lhomWithConstants (L := L) α σ

private lemma collapseConstantsMap_onFormula1 (α : Type w) (φ : L.BoundedFormula Empty 1) :
    (collapseConstantsMap L α).onFormula ((L.lhomWithConstants α).onBoundedFormula φ) =
      φ.liftAt 1 0 := by
  simpa using collapseConstantsMap_onFormula_lhomWithConstants (L := L) α φ

/-- Purely syntactic elimination of unused constants along `L.lhomWithConstants α`: adding fresh
constant symbols without axioms is conservative. -/
theorem ndProvable_of_lhomWithConstants (α : Type w) {Γ : L.Theory} {ψ : L.Sentence}
    (h : NDProvable ((L.lhomWithConstants α).onTheory Γ) ((L.lhomWithConstants α).onSentence ψ)) :
    NDProvable Γ ψ := by
  have hmap := NDProvable.mapConstToVar (collapseConstantsMap L α) h
  rw [collapseConstantsMap_onSentence] at hmap
  have himg : (collapseConstantsMap L α).onFormula '' ((L.lhomWithConstants α).onTheory Γ) =
      BoundedFormula.liftAt 1 0 '' Γ := by
    ext σ; simp only [Set.mem_image, LHom.onTheory]
    constructor
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      exact ⟨τ, hτ, (collapseConstantsMap_onSentence α τ).symm⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨(L.lhomWithConstants α).onSentence τ, ⟨τ, hτ, rfl⟩,
        collapseConstantsMap_onSentence α τ⟩
  rw [himg] at hmap
  exact .allNonempty (.allIntro hmap)

private noncomputable def retractConstMap (L : Language.{u, v}) {β : Type w₁} {α : Type w₂}
    (g : β → α) : ConstToVarMap L[[α]] L[[β]] 1 where
  onConst
    | .inl c => Term.func (l := 0) (.inl c) ![]
    | .inr a => by
      classical
      exact if h : ∃ b : β, g b = a then Term.func (l := 0) (.inr h.choose) ![]
        else Term.var (.inr (0 : Fin 1))
  onFunc
    | .inl f => .inl f
    | .inr e => e.elim
  onRel
    | .inl R => .inl R
    | .inr e => e.elim

private lemma retractConstMap_onTerm {β : Type w₁} {α : Type w₂} {g : β → α}
    (hg : Function.Injective g) :
    ∀ {m : ℕ} (t : L[[β]].Term (Empty ⊕ Fin m)),
      (retractConstMap L g).onTerm
        ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap g)).onTerm t) =
        (t.liftAt 1 0).relabel (Sum.map id (Fin.castLE (Nat.add_comm 1 m).ge)) := by
  intro m t
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    change (retractConstMap L g).onTerm (Term.var (.inr i)) = _
    simp only [ConstToVarMap.onTerm_var_inr, Term.liftAt, Term.relabel, Sum.map_inr,
      Nat.not_lt_zero, ↓reduceIte]
    congr 2; exact Fin.ext (by simp [Nat.add_comm])
  | func f ts ih =>
    rename_i l
    rcases f with f | c
    · cases l with
      | zero =>
        simp only [LHom.onTerm, retractConstMap, Term.liftAt, Term.relabel]
        change Term.func (L := L[[β]]) (Sum.inl f) _ = Term.func (L := L[[β]]) (Sum.inl f) _
        congr 1; funext i; exact i.elim0
      | succ l =>
        simp only [LHom.onTerm, retractConstMap, Term.liftAt, Term.relabel]
        change Term.func (L := L[[β]]) (Sum.inl f) _ = Term.func (L := L[[β]]) (Sum.inl f) _
        congr 1; funext i; exact ih i
    · cases l with
      | zero =>
        change β at c
        have hex : ∃ b : β, g b = g c := ⟨c, rfl⟩
        have hch : hex.choose = c := hg hex.choose_spec
        change ((retractConstMap L g).onConst (Sum.inr (g c))).relabel _ =
          Term.func (L := L[[β]]) (l := 0) (Sum.inr c) _
        simp only [retractConstMap, hex, ↓reduceDIte, hch, Term.relabel]
        congr 1; funext i; exact i.elim0
      | succ _ => cases c

private lemma retractConstMap_onFormula {β : Type w₁} {α : Type w₂} {g : β → α}
    (hg : Function.Injective g) :
    ∀ {m : ℕ} (φ : L[[β]].BoundedFormula Empty m),
      (retractConstMap L g).onFormula
        ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap g)).onBoundedFormula φ) =
        (φ.liftAt 1 0).castLE (Nat.add_comm 1 m).ge := by
  intro m φ
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change BoundedFormula.equal _ _ = BoundedFormula.equal _ _
    rw [retractConstMap_onTerm hg, retractConstMap_onTerm hg]
  | rel R ts =>
    rcases R with R | e
    · change BoundedFormula.rel (L := L[[β]]) (Sum.inl R) _ =
        BoundedFormula.rel (L := L[[β]]) (Sum.inl R) _
      congr 1; funext i; exact retractConstMap_onTerm hg (ts i)
    · cases e
  | imp φ₁ φ₂ ih₁ ih₂ =>
    exact congrArg₂ BoundedFormula.imp ih₁ ih₂
  | all φ ih =>
    have hall : φ.all.liftAt 1 0 = (φ.liftAt 1 0).all := by
      simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [hall]
    exact congrArg BoundedFormula.all ih

private lemma retractConstMap_onSentence {β : Type w₁} {α : Type w₂} {g : β → α}
    (hg : Function.Injective g) (σ : L[[β]].Sentence) :
    (retractConstMap L g).onFormula
      ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap g)).onSentence σ) =
      σ.liftAt 1 0 := by
  change (retractConstMap L g).onFormula
    ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap g)).onBoundedFormula σ) = _
  simpa using retractConstMap_onFormula (L := L) hg σ

/-- Purely syntactic elimination of unused constants along an injective map `g : β → α` on added
constants: if `ι(Γ) ⊢ ι(ψ)` in `L[[α]]`, then `Γ ⊢ ψ` in `L[[β]]`. -/
theorem ndProvable_of_constantsOnMap_injective {β : Type w₁} {α : Type w₂} {g : β → α}
    (hg : Function.Injective g) {Γ : L[[β]].Theory} {ψ : L[[β]].Sentence}
    (h : NDProvable ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap g)).onTheory Γ)
      ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap g)).onSentence ψ)) :
    NDProvable Γ ψ := by
  let ι := LHom.sumMap (LHom.id L) (LHom.constantsOnMap g)
  have hmap := NDProvable.mapConstToVar (retractConstMap L g) h
  rw [retractConstMap_onSentence hg] at hmap
  have himg : (retractConstMap L g).onFormula '' (ι.onTheory Γ) =
      BoundedFormula.liftAt 1 0 '' Γ := by
    ext σ; simp only [Set.mem_image, LHom.onTheory]
    constructor
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      exact ⟨τ, hτ, (retractConstMap_onSentence hg τ).symm⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨ι.onSentence τ, ⟨τ, hτ, rfl⟩, retractConstMap_onSentence hg τ⟩
  rw [himg] at hmap
  exact .allNonempty (.allIntro hmap)

private lemma sumMap_constantsOnMap_onTerm_injective {β : Type w₁} {α : Type w₂} {g : β → α}
    (hg : Function.Injective g) {m : ℕ} :
    Function.Injective
      ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap g)).onTerm (α := Empty ⊕ Fin m)) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | var x₁ =>
    cases t₂ with
    | var x₂ =>
      simp only [LHom.onTerm, Term.var.injEq] at h
      exact congrArg Term.var h
    | func _ _ => cases h
  | func f₁ ts₁ ih =>
    cases t₂ with
    | var _ => cases h
    | func f₂ ts₂ =>
      rename_i l₁ l₂
      simp only [LHom.onTerm, Term.func.injEq] at h
      obtain ⟨rfl, hf, hts⟩ := h
      have hf_eq : f₁ = f₂ := by
        have hf' := eq_of_heq hf
        rcases f₁ with f₁ | c₁ <;> rcases f₂ with f₂ | c₂
        · simp only [LHom.sumMap_onFunction, LHom.id_onFunction] at hf'
          exact congrArg Sum.inl (Sum.inl.inj hf')
        · cases hf'
        · cases hf'
        · cases l₁ with
          | zero =>
            simp only [LHom.sumMap_onFunction, LHom.constantsOnMap] at hf'
            exact congrArg Sum.inr (hg (Sum.inr.inj hf'))
          | succ _ => cases c₁
      subst hf_eq
      congr 1; funext i
      exact ih i (congrFun (eq_of_heq hts) i)

/-- Injectivity of `LHom.onBoundedFormula` for an injective map of added constants. -/
theorem sumMap_constantsOnMap_onBoundedFormula_injective {β : Type w₁} {α : Type w₂}
    {g : β → α} (hg : Function.Injective g) :
    ∀ {m : ℕ}, Function.Injective
      ((LHom.sumMap (LHom.id L) (LHom.constantsOnMap g)).onBoundedFormula
        (α := Empty) (k := m)) := by
  intro m φ₁
  induction φ₁ with
  | falsum =>
    intro φ₂ h
    cases φ₂ with
    | falsum => rfl
    | equal _ _ | rel _ _ | imp _ _ | all _ => cases h
  | equal t₁ t₂ =>
    intro φ₂ h
    cases φ₂ with
    | equal s₁ s₂ =>
      simp only [LHom.onBoundedFormula] at h
      injection h with _ h₁ h₂
      exact congrArg₂ BoundedFormula.equal
        (sumMap_constantsOnMap_onTerm_injective hg h₁)
        (sumMap_constantsOnMap_onTerm_injective hg h₂)
    | falsum | rel _ _ | imp _ _ | all _ => cases h
  | rel R₁ ts₁ =>
    intro φ₂ h
    cases φ₂ with
    | rel R₂ ts₂ =>
      simp only [LHom.onBoundedFormula] at h
      injection h with _ hl hR hts
      subst hl
      have hR_eq : R₁ = R₂ := by
        have hR' := eq_of_heq hR
        rcases R₁ with R₁ | e₁ <;> rcases R₂ with R₂ | e₂
        · simp only [LHom.sumMap_onRelation, LHom.id_onRelation] at hR'
          exact congrArg Sum.inl (Sum.inl.inj hR')
        · cases e₂
        · cases e₁
        · cases e₁
      subst hR_eq
      congr 1; funext i
      exact sumMap_constantsOnMap_onTerm_injective hg (congrFun (eq_of_heq hts) i)
    | falsum | equal _ _ | imp _ _ | all _ => cases h
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro φ₂ h
    cases φ₂ with
    | imp χ₁ χ₂ =>
      simp only [LHom.onBoundedFormula] at h
      injection h with _ h₁ h₂
      exact congrArg₂ BoundedFormula.imp (ih₁ h₁) (ih₂ h₂)
    | falsum | equal _ _ | rel _ _ | all _ => cases h
  | all ψ ih =>
    intro φ₂ h
    cases φ₂ with
    | all χ =>
      simp only [LHom.onBoundedFormula] at h
      injection h with _ h₁
      exact congrArg BoundedFormula.all (ih h₁)
    | falsum | equal _ _ | rel _ _ | imp _ _ => cases h

/-- Associativity isomorphism `(L[[α]])[[β]] →ᴸ L[[α ⊕ β]]` for iterated constant extensions. -/
def withConstantsAssoc (L : Language.{u, v}) (α : Type w₁) (β : Type w₂) :
    (L[[α]])[[β]] →ᴸ L[[α ⊕ β]] where
  onFunction {l} f :=
    match l, f with
    | 0, .inl (.inl f) => .inl f
    | 0, .inl (.inr a) => .inr (.inl a)
    | 0, .inr b => .inr (.inr b)
    | _ + 1, .inl (.inl f) => .inl f
    | _ + 1, .inl (.inr e) => e.elim
    | _ + 1, .inr e => e.elim
  onRelation {_l} R :=
    match R with
    | .inl (.inl R) => .inl R
    | .inl (.inr e) => e.elim
    | .inr e => e.elim

/-- Inverse associativity isomorphism `L[[α ⊕ β]] →ᴸ (L[[α]])[[β]]`. -/
def withConstantsAssocInv (L : Language.{u, v}) (α : Type w₁) (β : Type w₂) :
    L[[α ⊕ β]] →ᴸ (L[[α]])[[β]] where
  onFunction {l} f :=
    match l, f with
    | 0, .inl f => .inl (.inl f)
    | 0, .inr (.inl a) => .inl (.inr a)
    | 0, .inr (.inr b) => .inr b
    | _ + 1, .inl f => .inl (.inl f)
    | _ + 1, .inr e => e.elim
  onRelation {_l} R :=
    match R with
    | .inl R => .inl (.inl R)
    | .inr e => e.elim

theorem withConstantsAssoc_comp_inv (L : Language.{u, v}) (α : Type w₁) (β : Type w₂) :
    (withConstantsAssoc L α β).comp (withConstantsAssocInv L α β) = LHom.id L[[α ⊕ β]] := by
  ext l f
  · cases l with
    | zero => rcases f with f | (a | b) <;> rfl
    | succ l =>
      rcases f with f | e
      · rfl
      · cases e
  · rcases f with R | e
    · rfl
    · cases e

theorem withConstantsAssocInv_comp (L : Language.{u, v}) (α : Type w₁) (β : Type w₂) :
    (withConstantsAssocInv L α β).comp (withConstantsAssoc L α β) = LHom.id (L[[α]])[[β]] := by
  ext l f
  · cases l with
    | zero => rcases f with (f | a) | b <;> rfl
    | succ l =>
      rcases f with (f | e) | e
      · rfl
      · cases e
      · cases e
  · rcases f with (R | e) | e
    · rfl
    · cases e
    · cases e

/-- Inverse isomorphism `L[[PEmpty]] →ᴸ L` removing empty constant extensions. -/
def withConstantsPEmptyInv (L : Language.{u, v}) : L[[PEmpty.{w + 1}]] →ᴸ L where
  onFunction {l} f :=
    match l, f with
    | 0, .inl f => f
    | 0, .inr e => e.elim
    | _ + 1, .inl f => f
    | _ + 1, .inr e => e.elim
  onRelation {_l} R :=
    match R with
    | .inl R => R
    | .inr e => e.elim

theorem withConstantsPEmptyInv_comp (L : Language.{u, v}) :
    (withConstantsPEmptyInv.{u, v, w} L).comp (L.lhomWithConstants PEmpty.{w + 1}) = LHom.id L := by
  ext l f
  · cases l <;> rfl
  · rfl

end SyntacticRetractions

/-! ### 6. Lemma 3.3: $T^*$ is Conservative over $T$ (Purely Syntactic Proof) -/

section Lemma3_3

variable {L : Language.{u, v}}

/-- **Lemma 3.3(a), Step (1)**: If $\Gamma \cup \{\exists x\,\alpha(x) \to \alpha(c)\} \vdash \psi$,
then $\Gamma \vdash (\exists x\,\alpha(x) \to \alpha(c)) \to \psi$. -/
theorem lemma3_3a_step1 {Γ : L.Theory} {α : L.BoundedFormula Empty 1} {c : L.Constants}
    {ψ : L.Sentence} (h : NDProvable (insert (henkinWitnessSentence α c) Γ) ψ) :
    NDProvable Γ (henkinWitnessSentence α c ⟹ ψ) :=
  .impIntro h

/-- **Lemma 3.3(a), Step (2)**: Replacing a fresh constant $c$ not occurring in $\Gamma$, $\alpha$,
or $\psi$ by a fresh variable $y$ in a derivation of
$(\exists x\,\alpha(x) \to \alpha(c)) \to \psi$ yields a derivation of
$(\exists x\,\alpha(x) \to \alpha(y)) \to \psi$ from $\Gamma$ (purely syntactic translation
via `ConstToVarMap`). -/
theorem lemma3_3a_step2 {Γ : L.Theory} {α : L.BoundedFormula Empty 1} {ψ : L.Sentence}
    (h : NDProvable ((L.lhomWithConstants Unit).onTheory Γ)
      (henkinWitnessSentence ((L.lhomWithConstants Unit).onBoundedFormula α) (L.con ()) ⟹
        (L.lhomWithConstants Unit).onSentence ψ)) :
    NDProvable (BoundedFormula.liftAt 1 0 '' Γ) ((α.ex.liftAt 1 0 ⟹ α) ⟹ ψ.liftAt 1 0) := by
  have hmap := NDProvable.mapConstToVar (collapseConstantsMap L Unit) h
  have himg : (collapseConstantsMap L Unit).onFormula ''
      ((L.lhomWithConstants Unit).onTheory Γ) = BoundedFormula.liftAt 1 0 '' Γ := by
    ext σ; simp only [Set.mem_image, LHom.onTheory]
    constructor
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      exact ⟨τ, hτ, (collapseConstantsMap_onSentence Unit τ).symm⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨(L.lhomWithConstants Unit).onSentence τ, ⟨τ, hτ, rfl⟩,
        collapseConstantsMap_onSentence Unit τ⟩
  have hconcl : (collapseConstantsMap L Unit).onFormula
      (henkinWitnessSentence ((L.lhomWithConstants Unit).onBoundedFormula α) (L.con ()) ⟹
        (L.lhomWithConstants Unit).onSentence ψ) =
      ((α.ex.liftAt 1 0 ⟹ α) ⟹ ψ.liftAt 1 0) := by
    have hψ := collapseConstantsMap_onSentence Unit ψ
    have hα := collapseConstantsMap_onFormula1 Unit α
    have hex : (collapseConstantsMap L Unit).onFormula
        ((L.lhomWithConstants Unit).onBoundedFormula α).ex = α.ex.liftAt 1 0 := by
      have h1 : (collapseConstantsMap L Unit).onFormula
          ((L.lhomWithConstants Unit).onBoundedFormula α).ex =
          ((collapseConstantsMap L Unit).onFormula
            ((L.lhomWithConstants Unit).onBoundedFormula α)).ex := rfl
      rw [h1, hα]
      simp only [BoundedFormula.ex, BoundedFormula.not, BoundedFormula.liftAt,
        BoundedFormula.mapTermRel, BoundedFormula.castLE_rfl]
      rfl
    have hsub : (collapseConstantsMap L Unit).onFormula
        (((L.lhomWithConstants Unit).onBoundedFormula α).substIdxLast (constTerm0 (L.con ()))) =
        α := by
      rw [ConstToVarMap.onFormula_substLast, hα]
      have hc : (collapseConstantsMap L Unit).onTerm (constTerm0 (L.con ())) =
          Term.var (.inr (Fin.last 0)) := rfl
      rw [hc, substLast_liftAt0 α]
    change (((collapseConstantsMap L Unit).onFormula
        ((L.lhomWithConstants Unit).onBoundedFormula α).ex) ⟹
      (collapseConstantsMap L Unit).onFormula
        (((L.lhomWithConstants Unit).onBoundedFormula α).substIdxLast (constTerm0 (L.con ())))) ⟹
      (collapseConstantsMap L Unit).onFormula ((L.lhomWithConstants Unit).onSentence ψ) = _
    rw [hex, hsub, hψ]
  rw [himg, hconcl] at hmap
  exact hmap

/-- **Lemma 3.3(a), Step (3)**: Since the fresh variable $y$ does not occur free in $\Gamma$,
universal introduction ($\forall\mathrm{I}$) yields
$\Gamma \vdash \forall y\,[(\exists x\,\alpha(x) \to \alpha(y)) \to \psi]$. -/
theorem lemma3_3a_step3 {Γ : L.Theory} {α : L.BoundedFormula Empty 1} {ψ : L.Sentence}
    (h : NDProvable (BoundedFormula.liftAt 1 0 '' Γ) ((α.ex.liftAt 1 0 ⟹ α) ⟹ ψ.liftAt 1 0)) :
    NDProvable Γ ((α.ex.liftAt 1 0 ⟹ α) ⟹ ψ.liftAt 1 0).all :=
  .allIntro h

/-- **Lemma 3.3(a), Step (4)**: From $\Gamma \vdash \forall y\,[(\exists x\,\alpha(x) \to
\alpha(y)) \to \psi]$, natural deduction derives
$\Gamma \vdash \exists y\,(\exists x\,\alpha(x) \to \alpha(y)) \to \psi$. -/
theorem lemma3_3a_step4 {Γ : L.Theory} {α : L.BoundedFormula Empty 1} {ψ : L.Sentence}
    (h : NDProvable Γ ((α.ex.liftAt 1 0 ⟹ α) ⟹ ψ.liftAt 1 0).all) :
    NDProvable Γ ((α.ex.liftAt 1 0 ⟹ α).ex ⟹ ψ) := by
  let θ : L.BoundedFormula Empty 1 := α.ex.liftAt 1 0 ⟹ α
  refine .impIntro (.exElim (.premise (Set.mem_insert θ.ex Γ)) ?_)
  have h_lift : NDProvable (insert θ (BoundedFormula.liftAt 1 0 '' insert θ.ex Γ))
      ((θ ⟹ ψ.liftAt 1 0).all.liftAt 1 0) :=
    NDProvable.reiterateSubproof θ (.liftAt (NDProvable.reiterateSubproof θ.ex h))
  have hall_eq : (θ ⟹ ψ.liftAt 1 0).all.liftAt 1 0 = ((θ ⟹ ψ.liftAt 1 0).liftAt 1 0).all := by
    simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
  rw [hall_eq] at h_lift
  have helim := NDProvable.allElim (Term.var (.inr (Fin.last 0))) h_lift
  rw [substLast_liftAt0 (θ ⟹ ψ.liftAt 1 0)] at helim
  exact .impElim helim (.premise (Set.mem_insert θ _))

private lemma ndProvable_drinker {Γ : L.Theory} (α : L.BoundedFormula Empty 1) :
    NDProvable Γ (α.ex.liftAt 1 0 ⟹ α).ex := by
  let θ : L.BoundedFormula Empty 1 := α.ex.liftAt 1 0 ⟹ α
  have hlift_ex : θ.ex.liftAt 1 0 = (θ.liftAt 1 0).ex := by
    simp only [BoundedFormula.ex, BoundedFormula.not, BoundedFormula.liftAt,
      BoundedFormula.mapTermRel, BoundedFormula.castLE_rfl]
    rfl
  refine .orElim (NDProvable.em α.ex) ?_ ?_
  · refine .impIntro (.exElim (.premise (Set.mem_insert α.ex Γ)) ?_)
    rw [hlift_ex]
    refine .exIntro (Term.var (.inr (Fin.last 0))) ?_
    rw [substLast_liftAt0 θ]
    exact .impIntro (.premise (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · refine .impIntro (.allNonempty (.allIntro ?_))
    rw [hlift_ex]
    refine .exIntro (Term.var (.inr (Fin.last 0))) ?_
    rw [substLast_liftAt0 θ]
    refine .impIntro (.exFalso (.botIntro (.premise (Set.mem_insert _ _)) ?_))
    have hnot : (α.ex.liftAt 1 0).not = α.ex.not.liftAt 1 0 := by
      simp only [BoundedFormula.not, BoundedFormula.liftAt, BoundedFormula.mapTermRel]; rfl
    rw [hnot]
    exact .premise (Set.mem_insert_of_mem _ ⟨α.ex.not, Set.mem_insert _ _, rfl⟩)

/-- **Lemma 3.3(a), Step (5)**: From $\Gamma \vdash \exists y\,(\exists x\,\alpha(x) \to
\alpha(y)) \to \psi$, natural deduction derives
$\Gamma \vdash (\exists x\,\alpha(x) \to \exists y\,\alpha(y)) \to \psi$. -/
theorem lemma3_3a_step5 {Γ : L.Theory} {α : L.BoundedFormula Empty 1} {ψ : L.Sentence}
    (h : NDProvable Γ ((α.ex.liftAt 1 0 ⟹ α).ex ⟹ ψ)) :
    NDProvable Γ ((α.ex ⟹ α.ex) ⟹ ψ) :=
  .impIntro (NDProvable.reiterateSubproof (α.ex ⟹ α.ex) (.impElim h (ndProvable_drinker α)))

/-- **Lemma 3.3(a), Step (6)**: $\vdash \exists x\,\alpha(x) \to \exists y\,\alpha(y)$. -/
theorem lemma3_3a_step6 {Γ : L.Theory} (α : L.BoundedFormula Empty 1) :
    NDProvable Γ (α.ex ⟹ α.ex) :=
  .impIntro (.premise (Set.mem_insert α.ex Γ))

/-- **Lemma 3.3(a), Step (7)**: From $\Gamma \vdash (\exists x\,\alpha(x) \to \exists y\,\alpha(y))
\to \psi$ and $\vdash \exists x\,\alpha(x) \to \exists y\,\alpha(y)$, natural deduction derives
$\Gamma \vdash \psi$. -/
theorem lemma3_3a_step7 {Γ : L.Theory} {α : L.BoundedFormula Empty 1} {ψ : L.Sentence}
    (h₅ : NDProvable Γ ((α.ex ⟹ α.ex) ⟹ ψ)) :
    NDProvable Γ ψ :=
  .impElim h₅ (lemma3_3a_step6 α)

/-- **Lemma 3.3(a)**: Adding a single witness axiom $\exists x\,\alpha(x) \to \alpha(c)$ with a
fresh constant $c$ not occurring in $\Gamma$ or $\psi$ is conservative: if
$\Gamma \cup \{\exists x\,\alpha(x) \to \alpha(c)\} \vdash \psi$, then $\Gamma \vdash \psi$
(proved purely syntactically by chaining Steps (1)–(7)). -/
theorem ndProvable_of_insert_fresh_witnessAxiom (Γ : L.Theory)
    (α : L.BoundedFormula Empty 1) (ψ : L.Sentence)
    (h : NDProvable (insert (henkinWitnessSentence
      ((L.lhomWithConstants Unit).onBoundedFormula α) (L.con ()))
      ((L.lhomWithConstants Unit).onTheory Γ))
      ((L.lhomWithConstants Unit).onSentence ψ)) :
    NDProvable Γ ψ :=
  lemma3_3a_step7 (lemma3_3a_step5 (lemma3_3a_step4 (lemma3_3a_step3 (lemma3_3a_step2
    (lemma3_3a_step1 h)))))

private def finWitnessAxiom (F : Finset (WitnessIndex L)) (φ : { x // x ∈ F }) :
    L[[{ x // x ∈ F }]].Sentence :=
  henkinWitnessSentence ((L.lhomWithConstants { x // x ∈ F }).onBoundedFormula φ.1) (L.con φ)

private lemma ndProvable_finWitness_of_finset (T : L.Theory)
    (F : Finset (WitnessIndex L)) (ψ : L.Sentence)
    (h : NDProvable
      ((L.lhomWithConstants { x // x ∈ F }).onTheory T ∪ Set.range (finWitnessAxiom F))
      ((L.lhomWithConstants { x // x ∈ F }).onSentence ψ)) :
    NDProvable T ψ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hrange : Set.range (finWitnessAxiom (L := L) ∅) = ∅ := by
      ext σ; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro ⟨_, hx⟩; exact (Finset.notMem_empty _ hx).elim
    rw [hrange, Set.union_empty] at h
    exact ndProvable_of_lhomWithConstants { x // x ∈ (∅ : Finset (WitnessIndex L)) } h
  | @insert φ F hφ ih =>
    let g : { x // x ∈ F } ⊕ Unit → { x // x ∈ insert φ F } := fun
      | .inl ⟨x, hx⟩ => ⟨x, Finset.mem_insert_of_mem hx⟩
      | .inr () => ⟨φ, Finset.mem_insert_self φ F⟩
    have hg_inj : Function.Injective g := by
      rintro (⟨x₁, hx₁⟩ | ⟨⟩) (⟨x₂, hx₂⟩ | ⟨⟩) heq
      · simp only [g, Subtype.mk.injEq] at heq; subst heq; rfl
      · simp only [g, Subtype.mk.injEq] at heq; exact (hφ (heq ▸ hx₁)).elim
      · simp only [g, Subtype.mk.injEq] at heq; exact (hφ (heq.symm ▸ hx₂)).elim
      · rfl
    let L_F := L[[{ x // x ∈ F }]]
    let ι₁ : L[[{ x // x ∈ F } ⊕ Unit]] →ᴸ L[[{ x // x ∈ insert φ F }]] :=
      LHom.sumMap (LHom.id L) (LHom.constantsOnMap g)
    let ι₂ : L_F[[Unit]] →ᴸ L[[{ x // x ∈ F } ⊕ Unit]] :=
      withConstantsAssoc L { x // x ∈ F } Unit
    let ι₂Inv : L[[{ x // x ∈ F } ⊕ Unit]] →ᴸ L_F[[Unit]] :=
      withConstantsAssocInv L { x // x ∈ F } Unit
    let ι_F : L_F →ᴸ L[[{ x // x ∈ insert φ F }]] :=
      LHom.sumMap (LHom.id L) (LHom.constantsOnMap
        fun x : { x // x ∈ F } ↦ (⟨x.1, Finset.mem_insert_of_mem x.2⟩ :
          { x // x ∈ insert φ F }))
    let T_F : L_F.Theory :=
      (L.lhomWithConstants { x // x ∈ F }).onTheory T ∪ Set.range (finWitnessAxiom F)
    let α_F : L_F.BoundedFormula Empty 1 :=
      (L.lhomWithConstants { x // x ∈ F }).onBoundedFormula φ
    let ψ_F : L_F.Sentence := (L.lhomWithConstants { x // x ∈ F }).onSentence ψ
    let Γ_step : L_F[[Unit]].Theory :=
      insert (henkinWitnessSentence ((L_F.lhomWithConstants Unit).onBoundedFormula α_F)
        (L_F.con ())) ((L_F.lhomWithConstants Unit).onTheory T_F)
    have hcomp_base : ι₁.comp (ι₂.comp ((L_F.lhomWithConstants Unit).comp
        (L.lhomWithConstants { x // x ∈ F }))) = L.lhomWithConstants { x // x ∈ insert φ F } := by
      ext l f
      · cases l <;> rfl
      · rfl
    have hcomp_F : ι₁.comp (ι₂.comp (L_F.lhomWithConstants Unit)) = ι_F := by
      ext l f
      · cases l with
        | zero => rcases f with f | x <;> rfl
        | succ l =>
          rcases f with f | e
          · rfl
          · cases e
      · rcases f with R | e
        · rfl
        · cases e
    have hsub_img :
        ((L.lhomWithConstants { x // x ∈ insert φ F }).onTheory T ∪
          Set.range (finWitnessAxiom (insert φ F))) ⊆
        ι₁.onTheory (ι₂.onTheory Γ_step) := by
      rintro σ (⟨τ, hτ, rfl⟩ | ⟨⟨χ, hχ⟩, rfl⟩)
      · refine ⟨ι₂.onSentence ((L_F.lhomWithConstants Unit).onSentence
            ((L.lhomWithConstants { x // x ∈ F }).onSentence τ)),
          ⟨_, Set.mem_insert_of_mem _ ⟨_, .inl ⟨τ, hτ, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [← lhom_comp_onSentence, ← lhom_comp_onSentence, ← lhom_comp_onSentence,
          LHom.comp_assoc, LHom.comp_assoc, hcomp_base]
      · rcases Finset.mem_insert.1 hχ with hχφ | hχF
        · subst hχφ
          refine ⟨ι₂.onSentence (henkinWitnessSentence
            ((L_F.lhomWithConstants Unit).onBoundedFormula α_F) (L_F.con ())),
            ⟨_, Set.mem_insert _ _, rfl⟩, ?_⟩
          rw [← lhom_comp_onSentence, lhom_onSentence_henkinWitness]
          have hα_eq : (ι₁.comp ι₂).onBoundedFormula
              ((L_F.lhomWithConstants Unit).onBoundedFormula α_F) =
              (L.lhomWithConstants { x // x ∈ insert χ F }).onBoundedFormula χ := by
            rw [← lhom_comp_onBoundedFormula, ← lhom_comp_onBoundedFormula,
              LHom.comp_assoc, LHom.comp_assoc, hcomp_base]
          rw [hα_eq]; rfl
        · refine ⟨ι₂.onSentence ((L_F.lhomWithConstants Unit).onSentence
              (finWitnessAxiom F ⟨χ, hχF⟩)),
            ⟨_, Set.mem_insert_of_mem _ ⟨_, .inr ⟨⟨χ, hχF⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
          rw [← lhom_comp_onSentence, ← lhom_comp_onSentence, LHom.comp_assoc, hcomp_F]
          rw [finWitnessAxiom, lhom_onSentence_henkinWitness]
          have hχ_eq : ι_F.onBoundedFormula
              ((L.lhomWithConstants { x // x ∈ F }).onBoundedFormula χ) =
              (L.lhomWithConstants { x // x ∈ insert φ F }).onBoundedFormula χ := by
            rw [← lhom_comp_onBoundedFormula]
            have hcomp_χ : ι_F.comp (L.lhomWithConstants { x // x ∈ F }) =
                L.lhomWithConstants { x // x ∈ insert φ F } := by
              ext l f
              · cases l <;> rfl
              · rfl
            rw [hcomp_χ]
          rw [hχ_eq]; rfl
    have hψ_eq : (L.lhomWithConstants { x // x ∈ insert φ F }).onSentence ψ =
        ι₁.onSentence (ι₂.onSentence ((L_F.lhomWithConstants Unit).onSentence ψ_F)) := by
      rw [← lhom_comp_onSentence, ← lhom_comp_onSentence, ← lhom_comp_onSentence,
        LHom.comp_assoc, LHom.comp_assoc, hcomp_base]
    have h1 : NDProvable (ι₁.onTheory (ι₂.onTheory Γ_step))
        (ι₁.onSentence (ι₂.onSentence ((L_F.lhomWithConstants Unit).onSentence ψ_F))) :=
      hψ_eq ▸ h.mono hsub_img
    have h2 : NDProvable (ι₂.onTheory Γ_step)
        (ι₂.onSentence ((L_F.lhomWithConstants Unit).onSentence ψ_F)) :=
      ndProvable_of_constantsOnMap_injective hg_inj h1
    have h3 : NDProvable Γ_step ((L_F.lhomWithConstants Unit).onSentence ψ_F) := by
      have hmap := NDProvable.mapLHom_sentence ι₂Inv h2
      rwa [← lhom_comp_onTheory, ← lhom_comp_onSentence,
        withConstantsAssocInv_comp, lhom_id_onTheory, lhom_id_onSentence] at hmap
    exact ih (ndProvable_of_insert_fresh_witnessAxiom T_F α_F ψ_F h3)

/-- **Lemma 3.3(b) (Finite Set of Witness Axioms)**: For any finite set $F$ of witness axioms
$\{\delta_1, \dots, \delta_n\}$, $T \cup \{\delta_1, \dots, \delta_n\} \vdash \psi \leftrightarrow
T \vdash \psi$ for every sentence $\psi$ of $L$ (purely syntactic proof reducing to `L[[F]]` and
inducting via Lemma 3.3(a)). -/
theorem ndProvable_union_finset_witnessAxiom_iff (T : L.Theory)
    (F : Finset (L.BoundedFormula Empty 1)) (ψ : L.Sentence) :
    NDProvable ((starLHom L).onTheory T ∪ (witnessAxiom '' (F : Set (L.BoundedFormula Empty 1))))
      ((starLHom L).onSentence ψ) ↔ NDProvable T ψ := by
  refine ⟨fun h ↦ ?_, ndProvable_onSentence_of_isLanguageExtension Set.subset_union_left⟩
  let ι : L[[{ x // x ∈ F }]] →ᴸ StarLanguage L :=
    LHom.sumMap (LHom.id L) (LHom.constantsOnMap Subtype.val)
  have hcomp : ι.comp (L.lhomWithConstants { x // x ∈ F }) = starLHom L := by
    ext l f
    · cases l <;> rfl
    · rfl
  have hsub : ((starLHom L).onTheory T ∪ (witnessAxiom '' (F : Set (L.BoundedFormula Empty 1)))) ⊆
      ι.onTheory ((L.lhomWithConstants { x // x ∈ F }).onTheory T ∪
        Set.range (finWitnessAxiom F)) := by
    rintro σ (⟨τ, hτ, rfl⟩ | ⟨φ, hφ, rfl⟩)
    · refine ⟨(L.lhomWithConstants { x // x ∈ F }).onSentence τ, .inl ⟨τ, hτ, rfl⟩, ?_⟩
      rw [← lhom_comp_onSentence, hcomp]
    · refine ⟨finWitnessAxiom F ⟨φ, hφ⟩, .inr ⟨⟨φ, hφ⟩, rfl⟩, ?_⟩
      rw [finWitnessAxiom, lhom_onSentence_henkinWitness, ← lhom_comp_onBoundedFormula, hcomp]
      rfl
  have hψ : (starLHom L).onSentence ψ =
      ι.onSentence ((L.lhomWithConstants { x // x ∈ F }).onSentence ψ) := by
    rw [← lhom_comp_onSentence, hcomp]
  have h1 := ndProvable_of_constantsOnMap_injective Subtype.val_injective (hψ ▸ h.mono hsub)
  exact ndProvable_finWitness_of_finset T F ψ h1

/-- Derivability of an $L$-sentence $\psi$ from `starAxiomSet T` is equivalent to derivability from
$T$. -/
theorem ndProvable_starAxiomSet_iff (T : L.Theory) (ψ : L.Sentence) :
    NDProvable (starAxiomSet T) ((starLHom L).onSentence ψ) ↔ NDProvable T ψ := by
  classical
  refine ⟨fun h ↦ ?_, ndProvable_onSentence_of_isLanguageExtension Set.subset_union_left⟩
  obtain ⟨G, hGsub, hG⟩ := NDProvable.exists_finset h
  have hexF : ∀ H : Finset (StarLanguage L).Sentence,
      (H : Set (StarLanguage L).Sentence) ⊆ starAxiomSet T →
      ∃ F : Finset (L.BoundedFormula Empty 1),
        (H : Set (StarLanguage L).Sentence) ⊆
          (starLHom L).onTheory T ∪ (witnessAxiom '' (F : Set (L.BoundedFormula Empty 1))) := by
    intro H; induction H using Finset.induction_on with
    | empty => intro _; exact ⟨∅, by simp⟩
    | @insert a H _ ih =>
      intro hH
      obtain ⟨F, hF⟩ := ih ((Finset.coe_subset.2 (Finset.subset_insert a H)).trans hH)
      rcases hH (Finset.mem_coe.2 (Finset.mem_insert_self a H)) with haT | ⟨φ, rfl⟩
      · exact ⟨F, by simp [Set.insert_subset_iff, haT, hF]⟩
      · refine ⟨insert φ F, ?_⟩
        simp only [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨.inr ⟨φ, Set.mem_insert φ _, rfl⟩,
          hF.trans (Set.union_subset_union_right _ (Set.image_mono (Set.subset_insert φ _)))⟩
  obtain ⟨F, hF⟩ := hexF G hGsub
  exact (ndProvable_union_finset_witnessAxiom_iff T F ψ).1 (hG.mono hF)

/-- Derivability of an $L$-sentence $\psi$ from $T^*$ is equivalent to derivability from $T$. -/
@[simp]
theorem ndProvable_starTheory_iff (T : L.Theory) (ψ : L.Sentence) :
    NDProvable (starTheory T) ((starLHom L).onSentence ψ) ↔ NDProvable T ψ := by
  rw [starTheory, ndProvable_deductiveClosure_iff, ndProvable_starAxiomSet_iff]

/-- **Lemma 3.3**: $T^*$ is conservative over $T$. -/
theorem isConservativeExtension_starTheory (T : L.Theory) :
    IsConservativeExtension (starLHom L) T (starTheory T) :=
  ⟨isLanguageExtension_starTheory T, ndProvable_starTheory_iff T⟩

/-- For a deductively closed theory $T$, $T^* \cap L = T$. -/
theorem preimage_starTheory_eq (T : L.Theory) (hT : IsDeductivelyClosedTheory T) :
    (starLHom L).onSentence ⁻¹' starTheory T = T :=
  (isConservativeExtension_iff_preimage_eq (starLHom L) hT
    (isDeductivelyClosedTheory_starTheory T) (isLanguageExtension_starTheory T)).1
    (isConservativeExtension_starTheory T)

end Lemma3_3

end Papers.arxiv_2108_06015

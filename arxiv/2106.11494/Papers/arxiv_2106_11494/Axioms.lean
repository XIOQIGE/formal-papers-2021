module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Bjorndahl and Joseph Y. Halpern, "Language-based Decisions", arXiv:2106.11494 (v1),
https://arxiv.org/abs/2106.11494 (EPTCS 335, 2021, pp. 55-67, DOI: 10.4204/EPTCS.335.5).
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2106_11494.Defs

/-!
# Cancellation, Selection Axioms, and Atom-Closeness Preorders

This module formalizes the action-atom profile calculus, cancellation properties, conditional
preference identities, and atom-closeness well-order lemmas from Adam Bjorndahl and Joseph Y.
Halpern, *Language-based Decisions* (`language-based_decisions.tex`,
`arXiv:2106.11494v1`).

## Main declarations

- **Action-atom profiles and cancellation (`Section 3.1`)**:
  - `Papers.arxiv_2106_11494.actionProfile_doAct`,
    `Papers.arxiv_2106_11494.actionProfile_ifThenElse_of_entails`,
    `Papers.arxiv_2106_11494.actionProfile_ifThenElse_of_not_entails`,
    `Papers.arxiv_2106_11494.actionProfile_ifThenElse_of_entails_neg`,
    `Papers.arxiv_2106_11494.actionProfile_ifThen_of_entails`,
    `Papers.arxiv_2106_11494.actionProfile_ifThen_of_not_entails`: simplification rules for
    $f_\alpha : 2^\Phi \to F$.
  - `Papers.arxiv_2106_11494.evalAction_eq_select_actionProfile`: semantic bridge between
    `evalAction` and `actionProfile` at states satisfying an atom.
  - `Papers.arxiv_2106_11494.satisfiesCanc_iff`,
    `Papers.arxiv_2106_11494.SatisfiesCanc.refl`,
    `Papers.arxiv_2106_11494.SatisfiesCanc.trans`,
    `Papers.arxiv_2106_11494.SatisfiesCanc.isPreferenceRel`,
    `Papers.arxiv_2106_11494.SatisfiesCanc.indiff_of_actionProfile_eq`,
    `Papers.arxiv_2106_11494.SatisfiesCanc.independence`,
    `Papers.arxiv_2106_11494.SatisfiesCanc.independence_mem`,
    `Papers.arxiv_2106_11494.IsLanguageBasedSEURep.satisfiesCanc`: derived properties of
    `(Canc)` and necessity for any language-based SEU representation.
- **Conditional preference and selection axioms (`Section 3.2`)**:
  - `Papers.arxiv_2106_11494.condStrictPref_iff_condPref`,
    `Papers.arxiv_2106_11494.condIndiff_iff_condPref`,
    `Papers.arxiv_2106_11494.CondIndiff.symm`,
    `Papers.arxiv_2106_11494.CondIndiff.trans`,
    `Papers.arxiv_2106_11494.SatisfiesCanc.condPref_iff_forall_ifThenElse`,
    `Papers.arxiv_2106_11494.SatisfiesCanc.condIndiff_iff_forall_ifThenElse`: conditional
    preference identities and independence from the default `else` branch under `(Canc)`.
  - `Papers.arxiv_2106_11494.satisfiesSSC_iff_forall_fin_of_satisfiable`: equivalence of
    `(SSC)` over nonempty disjunctions and arbitrary finite disjunctions under satisfiability.
- **Completeness, well-order extensions, and `min` reductions**:
  - `Papers.arxiv_2106_11494.atomPreorder_total`: completeness of $\sqsubseteq_W$ from `(SSC)`.
  - `Papers.arxiv_2106_11494.atomPreorder_isPreferenceRel`,
    `Papers.arxiv_2106_11494.exists_wellOrder_extending_atomPreorder`,
    `Papers.arxiv_2106_11494.atomPreorder_least_of_satisfiesCent`,
    `Papers.arxiv_2106_11494.exists_wellOrder_extending_atomPreorder_with_least`,
    `Papers.arxiv_2106_11494.exists_wellOrder_extending_atomPreorder_with_least_of_canc`: total
    preorder structure and well-order extensions $\le_W$ with minimal element $\varphi_W$.
  - `Papers.arxiv_2106_11494.minAtom`, `Papers.arxiv_2106_11494.condIndiff_do_minAtom`,
    `Papers.arxiv_2106_11494.condIndiff_do_minAtom_of_canc`,
    `Papers.arxiv_2106_11494.exists_wellOrder_extending_atomPreorder_and_minAtom`: minimal
    compatible atom $\mathrm{min}_\le(W, \varphi)$ and conditional indifference
    $\mathrm{do}(\varphi) \sim_W \mathrm{do}(\varphi_{\mathrm{min}_\le(W, \varphi)})$.

## Source correspondence

References are to `language-based_decisions.tex`
(`arXiv:2106.11494v1`):
- Section 3.1 (`\label{sec:canc}`, lines 636–769): `actionProfile_*`,
  `evalAction_eq_select_actionProfile`, `SatisfiesCanc.refl`, `SatisfiesCanc.trans`,
  `SatisfiesCanc.independence`, `SatisfiesCanc.independence_mem`,
  `SatisfiesCanc.indiff_of_actionProfile_eq`, `IsLanguageBasedSEURep.satisfiesCanc`.
- Section 3.2 (`\label{sec:selax}`, lines 772–900) and Appendix A (`\label{app:prf}`,
  lines 1141–1193): `condStrictPref_iff_condPref`, `condIndiff_iff_condPref`,
  `SatisfiesCanc.condPref_iff_forall_ifThenElse`,
  `SatisfiesCanc.condIndiff_iff_forall_ifThenElse`, Lemma 3 (`\label{lem:com}`:
  `atomPreorder_total`), Lemma 4 (`\label{lem:wll}`: `atomPreorder_isPreferenceRel`,
  `exists_wellOrder_extending_atomPreorder`, `exists_wellOrder_extending_atomPreorder_with_least`),
  `minAtom`, and Lemma 5 (`\label{lem:asif}`: `condIndiff_do_minAtom`).

## Formalization notes

Standing assumptions that every $\varphi \in F$ is satisfiable and that $\succeq$ is transitive via
`(Canc)` are passed as explicit hypotheses on the corresponding declarations.
-/

public section

namespace Papers.arxiv_2106_11494

open PropositionalLogic Order

section ActionProfile

variable {Φ Ω : Type*}

@[simp, grind =]
lemma actionProfile_doAct [Fintype Φ] {F : Finset (PropFormula Φ)} (φ : F) (X : Finset Φ) :
    actionProfile (.doAct φ) X = φ := by
  rw [actionProfile_def]

@[simp, grind =]
lemma actionProfile_ifThenElse_of_entails [Fintype Φ] {F : Finset (PropFormula Φ)}
    {ψ : PropFormula Φ} (α β : Action F) {X : Finset Φ}
    (h : Entails (atomFormula X) ψ) :
    actionProfile (.ifThenElse ψ α β) X = actionProfile α X := by
  classical
  rw [actionProfile_def]
  simp [h]

@[simp, grind =]
lemma actionProfile_ifThenElse_of_not_entails [Fintype Φ] {F : Finset (PropFormula Φ)}
    {ψ : PropFormula Φ} (α β : Action F) {X : Finset Φ}
    (h : ¬ Entails (atomFormula X) ψ) :
    actionProfile (.ifThenElse ψ α β) X = actionProfile β X := by
  classical
  rw [actionProfile_def]
  simp [h]

/-- Branching identity for `actionProfile` when an atom entails `¬ ψ`. -/
lemma actionProfile_ifThenElse_of_entails_neg [Fintype Φ] {F : Finset (PropFormula Φ)}
    {ψ : PropFormula Φ} (α β : Action F) {X : Finset Φ}
    (h : Entails (atomFormula X) (.neg ψ)) :
    actionProfile (.ifThenElse ψ α β) X = actionProfile β X :=
  actionProfile_ifThenElse_of_not_entails α β
    fun hent ↦ not_entails_atomFormula_and_neg X ψ ⟨hent, h⟩

@[simp, grind =]
lemma actionProfile_ifThen_of_entails [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hTop : (.top : PropFormula Φ) ∈ F) {ψ : PropFormula Φ} (α : Action F)
    {X : Finset Φ} (h : Entails (atomFormula X) ψ) :
    actionProfile (Action.ifThen hTop ψ α) X = actionProfile α X := by
  rw [Action.ifThen_def, actionProfile_ifThenElse_of_entails α _ h]

@[simp, grind =]
lemma actionProfile_ifThen_of_not_entails [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hTop : (.top : PropFormula Φ) ∈ F) {ψ : PropFormula Φ} (α : Action F)
    {X : Finset Φ} (h : ¬ Entails (atomFormula X) ψ) :
    actionProfile (Action.ifThen hTop ψ α) X = ⟨.top, hTop⟩ := by
  rw [Action.ifThen_def, actionProfile_ifThenElse_of_not_entails α _ h, actionProfile_doAct]

/-- On any state `ω` satisfying the atom `atomFormula X`, evaluating an action `α` in a selection
model `(M, c)` coincides with applying `c` to `actionProfile α X`. -/
theorem evalAction_eq_select_actionProfile [Fintype Φ] {M : BasicModel Φ Ω}
    {F : Finset (PropFormula Φ)} (c : SelectionFunction M F) (α : Action F) {ω : Ω}
    {X : Finset Φ} (hω : ω ∈ M.truthSet (atomFormula X)) :
    evalAction c α ω = c.select ω (actionProfile α X) := by
  have hω' : ω ∈ truthSet M.val (atomFormula X) := by
    rwa [BasicModel.truthSet_def] at hω
  have hvalAt : valAt M.val ω = indicator X := by
    funext p
    have hp := (mem_truthSet_atomFormula_iff M.val ω X).mp hω' p
    cases hmem : valAt M.val ω p
    · symm
      rw [indicator_eq_false_iff]
      intro hpX
      have ht := (valAt_eq_true_iff M.val ω p).mpr (hp.mpr hpX)
      rw [hmem] at ht
      exact absurd ht (by decide)
    · symm
      rw [indicator_eq_true_iff]
      exact hp.mp ((valAt_eq_true_iff M.val ω p).mp hmem)
  have hmem_iff : ∀ ψ : PropFormula Φ,
      ω ∈ M.truthSet ψ ↔ Entails (atomFormula X) ψ := fun ψ ↦ by
    rw [BasicModel.truthSet_def, mem_truthSet_iff_eval, hvalAt, entails_atomFormula_iff_eval]
  induction α with
  | doAct φ => simp
  | ifThenElse ψ α β ihα ihβ =>
    by_cases hψ : Entails (atomFormula X) ψ
    · rw [evalAction_ifThenElse_of_mem c α β ((hmem_iff ψ).mpr hψ),
        actionProfile_ifThenElse_of_entails α β hψ, ihα]
    · rw [evalAction_ifThenElse_of_not_mem c α β]
      · rw [actionProfile_ifThenElse_of_not_entails α β hψ, ihβ]
      · exact mt (hmem_iff ψ).mp hψ

end ActionProfile

section Cancellation

variable {Φ : Type*}

/-- Characterization of `SatisfiesCanc` via multiset equality across all atoms. -/
@[simp, grind =]
lemma satisfiesCanc_iff [Fintype Φ] {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop} :
    SatisfiesCanc R ↔
      ∀ (n : ℕ) (a b : Fin (n + 1) → Action F),
        (∀ X : Finset Φ, Multiset.ofList (List.ofFn fun i ↦ actionProfile (a i) X) =
          Multiset.ofList (List.ofFn fun i ↦ actionProfile (b i) X)) →
        (∀ i : Fin n, R (a i.castSucc) (b i.castSucc)) →
        R (b (Fin.last n)) (a (Fin.last n)) := by
  rw [satisfiesCanc_def]
  exact Iff.rfl

/-- `(Canc)` implies reflexivity of `R`. -/
theorem SatisfiesCanc.refl [Fintype Φ] {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop} (hCanc : SatisfiesCanc R) (α : Action F) : R α α := by
  rw [satisfiesCanc_def] at hCanc
  exact SatisfiesCancellationAlong.refl hCanc α

/-- `(Canc)` implies transitivity of `R`. -/
theorem SatisfiesCanc.trans [Fintype Φ] {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop} (hCanc : SatisfiesCanc R) {α β γ : Action F}
    (h₁ : R α β) (h₂ : R β γ) : R α γ := by
  rw [satisfiesCanc_def] at hCanc
  exact SatisfiesCancellationAlong.trans hCanc h₁ h₂

/-- A complete binary relation on actions satisfying `(Canc)` is a total preorder
(`Order.IsPreferenceRel`). -/
theorem SatisfiesCanc.isPreferenceRel [Fintype Φ] {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop} (hCanc : SatisfiesCanc R)
    (htot : ∀ α β : Action F, R α β ∨ R β α) : IsPreferenceRel R := by
  rw [satisfiesCanc_def] at hCanc
  exact SatisfiesCancellationAlong.isPreferenceRel hCanc htot

/-- `(Canc)` implies indifference between actions with identical atom profiles
`actionProfile α = actionProfile β`. -/
theorem SatisfiesCanc.indiff_of_actionProfile_eq [Fintype Φ] {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop} (hCanc : SatisfiesCanc R) {α β : Action F}
    (h : actionProfile α = actionProfile β) : Indiff R α β := by
  rw [satisfiesCanc_def] at hCanc
  have hanti := SatisfiesCancellationAlong.antisymmRel_of_eq hCanc h
  rw [indiff_iff]
  exact ⟨hanti.1, hanti.2⟩

/-- `(Canc)` implies independence of the `else` branch for any test formula `ψ`. -/
theorem SatisfiesCanc.independence [Fintype Φ] {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop} (hCanc : SatisfiesCanc R)
    (α β γ γ' : Action F) (ψ : PropFormula Φ) :
    R (.ifThenElse ψ α γ) (.ifThenElse ψ β γ) ↔
      R (.ifThenElse ψ α γ') (.ifThenElse ψ β γ') := by
  rw [satisfiesCanc_def] at hCanc
  refine SatisfiesCancellationAlong.independence hCanc
    (p := fun X ↦ Entails (atomFormula X) ψ) ?_ ?_
  · intro X hX
    simp [hX]
  · intro X hX
    simp [hX]

/-- `(Canc)` implies independence of the `else` branch for any test formula `φ ∈ F`. -/
theorem SatisfiesCanc.independence_mem [Fintype Φ] {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop} (hCanc : SatisfiesCanc R)
    (α β γ γ' : Action F) (φ : F) :
    R (.ifThenElse φ.1 α γ) (.ifThenElse φ.1 β γ) ↔
      R (.ifThenElse φ.1 α γ') (.ifThenElse φ.1 β γ') :=
  hCanc.independence α β γ γ' φ.1

/-- Any relation admitting a finite language-based SEU representation satisfies `(Canc)`. -/
theorem IsLanguageBasedSEURep.satisfiesCanc [Fintype Φ] {Ω : Type*} [Fintype Ω]
    {F : Finset (PropFormula Φ)} {R : Action F → Action F → Prop}
    {M : BasicModel Φ Ω} {c : SelectionFunction M F} {π u : Ω → ℝ}
    (hrep : IsLanguageBasedSEURep R M c π u) :
    SatisfiesCanc R := by
  classical
  rw [isLanguageBasedSEURep_def] at hrep
  let uStar : Finset Φ → F → ℝ := fun X φ ↦
    ∑ ω : Ω, if ω ∈ M.truthSet (atomFormula X) then π ω * u (c.select ω φ) else 0
  have hsum_eq : ∀ α : Action F,
      expectedUtility c π u α = ∑ X : Finset Φ, uStar X (actionProfile α X) := by
    intro α
    rw [expectedUtility_def]
    have huniv : (Finset.univ : Finset Ω) =
        Finset.univ.biUnion fun X : Finset Φ ↦
          Finset.univ.filter fun ω : Ω ↦ ω ∈ M.truthSet (atomFormula X) := by
      ext ω
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      have hcov : ω ∈ ⋃ X : Finset Φ, M.truthSet (atomFormula X) := by
        simp only [BasicModel.truthSet_def]
        have hu : ⋃ X : Finset Φ, truthSet M.val (atomFormula X) = Set.univ :=
          iUnion_truthSet_atomFormula_eq_univ M.val
        rw [hu]
        trivial
      exact Set.mem_iUnion.mp hcov
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Finset Φ))
        fun X : Finset Φ ↦ Finset.univ.filter fun ω : Ω ↦ ω ∈ M.truthSet (atomFormula X) := by
      intro X _ Y _ hXY
      rw [Function.onFun, Finset.disjoint_left]
      intro ω hX hY
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, BasicModel.truthSet_def] at hX hY
      exact (disjoint_truthSet_atomFormula M.val hXY).le_bot ⟨hX, hY⟩
    conv_lhs =>
      rw [huniv, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    simp only [uStar, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rw [evalAction_eq_select_actionProfile c α hω]
  have hu_rep : ∀ α β : Action F,
      R α β ↔ ∑ X : Finset Φ, uStar X (actionProfile α X) ≥
        ∑ X : Finset Φ, uStar X (actionProfile β X) := by
    intro α β
    rw [hrep.2 α β, hsum_eq α, hsum_eq β]
  rw [satisfiesCanc_def]
  exact (SatisfiesCancellationAlong.of_additiveUtility hu_rep).2

end Cancellation

section ConditionalPreferenceAndAxioms

variable {Φ : Type*}

/-- Strict conditional preference expressed directly via `CondPref`. -/
lemma condStrictPref_iff_condPref {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {R : Action F → Action F → Prop}
    {φ : PropFormula Φ} {α β : Action F} :
    CondStrictPref hTop R φ α β ↔ CondPref hTop R φ α β ∧ ¬ CondPref hTop R φ β α := by
  rw [condStrictPref_iff, strictPref_iff, condPref_iff, condPref_iff]

/-- Conditional indifference expressed directly via `CondPref`. -/
lemma condIndiff_iff_condPref {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {R : Action F → Action F → Prop}
    {φ : PropFormula Φ} {α β : Action F} :
    CondIndiff hTop R φ α β ↔ CondPref hTop R φ α β ∧ CondPref hTop R φ β α := by
  rw [condIndiff_iff, indiff_iff, condPref_iff, condPref_iff]

/-- Symmetry of conditional indifference. -/
theorem CondIndiff.symm {F : Finset (PropFormula Φ)} {hTop : (.top : PropFormula Φ) ∈ F}
    {R : Action F → Action F → Prop} {φ : PropFormula Φ} {α β : Action F}
    (h : CondIndiff hTop R φ α β) : CondIndiff hTop R φ β α :=
  condIndiff_iff.mpr (Indiff.symm (condIndiff_iff.mp h))

/-- Transitivity of conditional indifference whenever `R` is transitive. -/
theorem CondIndiff.trans {F : Finset (PropFormula Φ)} {hTop : (.top : PropFormula Φ) ∈ F}
    {R : Action F → Action F → Prop} (htrans : ∀ a b c, R a b → R b c → R a c)
    {φ : PropFormula Φ} {α β γ : Action F}
    (h₁ : CondIndiff hTop R φ α β) (h₂ : CondIndiff hTop R φ β γ) :
    CondIndiff hTop R φ α γ :=
  condIndiff_iff.mpr (Indiff.trans htrans (condIndiff_iff.mp h₁) (condIndiff_iff.mp h₂))

/-- Under `(Canc)`, conditional preference `α ⪰_φ β` holds iff
`(if φ then α else γ) ⪰ (if φ then β else γ)` for every fallback action `γ`. -/
theorem SatisfiesCanc.condPref_iff_forall_ifThenElse [Fintype Φ]
    {F : Finset (PropFormula Φ)} (hTop : (.top : PropFormula Φ) ∈ F)
    {R : Action F → Action F → Prop} (hCanc : SatisfiesCanc R)
    (φ : PropFormula Φ) (α β : Action F) :
    CondPref hTop R φ α β ↔ ∀ γ : Action F, R (.ifThenElse φ α γ) (.ifThenElse φ β γ) := by
  refine ⟨fun h γ ↦ ?_, fun h ↦ ?_⟩
  · rw [condPref_iff, Action.ifThen_def, Action.ifThen_def] at h
    exact (hCanc.independence α β (.doAct ⟨.top, hTop⟩) γ φ).mp h
  · rw [condPref_iff, Action.ifThen_def, Action.ifThen_def]
    exact h (.doAct ⟨.top, hTop⟩)

/-- Under `(Canc)`, conditional indifference `α ~_φ β` holds iff
`(if φ then α else γ) ~ (if φ then β else γ)` for every fallback action `γ`. -/
theorem SatisfiesCanc.condIndiff_iff_forall_ifThenElse [Fintype Φ]
    {F : Finset (PropFormula Φ)} (hTop : (.top : PropFormula Φ) ∈ F)
    {R : Action F → Action F → Prop} (hCanc : SatisfiesCanc R)
    (φ : PropFormula Φ) (α β : Action F) :
    CondIndiff hTop R φ α β ↔
      ∀ γ : Action F, Indiff R (.ifThenElse φ α γ) (.ifThenElse φ β γ) := by
  rw [condIndiff_iff_condPref, hCanc.condPref_iff_forall_ifThenElse hTop φ α β,
    hCanc.condPref_iff_forall_ifThenElse hTop φ β α]
  refine ⟨fun ⟨h₁, h₂⟩ γ ↦ indiff_iff.mpr ⟨h₁ γ, h₂ γ⟩, fun h ↦ ?_⟩
  exact ⟨fun γ ↦ (indiff_iff.mp (h γ)).1, fun γ ↦ (indiff_iff.mp (h γ)).2⟩

/-- When every formula in `F` is satisfiable, `(SSC)` (stated over nonempty disjunctions
`Fin (n + 1)`) is equivalent to quantification over arbitrary finite disjunctions `Fin n`. -/
theorem satisfiesSSC_iff_forall_fin_of_satisfiable [Fintype Φ] {F : Finset (PropFormula Φ)}
    (hTop : (.top : PropFormula Φ) ∈ F) (hSat : ∀ φ ∈ F, IsSatisfiable φ)
    (R : Action F → Action F → Prop) :
    SatisfiesSSC hTop R ↔
      ∀ (φ : F) (n : ℕ) (φs : Fin n → F),
        SemEquiv φ.1 (disjList (List.ofFn fun i ↦ (φs i).1)) →
        ∀ X : Finset Φ, ∃ i : Fin n, ∀ ψ : F, Entails (φs i).1 ψ.1 → Entails ψ.1 φ.1 →
          CondIndiff hTop R (atomFormula X) (.doAct ψ) (.doAct (φs i)) := by
  refine ⟨fun h φ n φs hEq X ↦ ?_, fun h ↦ satisfiesSSC_iff.mpr fun φ n ↦ h φ (n + 1)⟩
  cases n with
  | zero =>
    exfalso
    obtain ⟨v, hv⟩ := hSat φ.1 φ.2
    have hbot : eval v (disjList (List.ofFn fun i : Fin 0 ↦ (φs i).1)) = true := by
      rw [← semEquiv_iff_eval.mp hEq v]
      exact hv
    simp at hbot
  | succ m => exact (satisfiesSSC_iff.mp h) φ m φs hEq X

end ConditionalPreferenceAndAxioms

section SelectionWellOrderLemmas

variable {Φ : Type*}

/-- `(SSC)` implies that each closeness relation `atomPreorder ... R W` is complete. -/
theorem atomPreorder_total [Fintype Φ] {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} (hSSC : SatisfiesSSC hTop R) (W X Y : Finset Φ) :
    atomPreorder hTop hAtoms hDisj R W X Y ∨ atomPreorder hTop hAtoms hDisj R W Y X := by
  let φ : F := ⟨.or (atomFormula X) (atomFormula Y), hDisj X Y⟩
  let φs : Fin 2 → F := fun i ↦
    if i = 0 then ⟨atomFormula X, hAtoms X⟩ else ⟨atomFormula Y, hAtoms Y⟩
  have hEq : SemEquiv φ.1 (disjList (List.ofFn fun i ↦ (φs i).1)) := by
    rw [semEquiv_iff_eval]
    intro v
    simp [φ, φs, List.ofFn_succ, List.ofFn_zero]
  obtain ⟨i, hi⟩ := (satisfiesSSC_iff.mp hSSC) φ 1 φs hEq W
  by_cases h0 : i = 0
  · subst h0
    left
    rw [atomPreorder_iff]
    have hi0 : (φs 0).1 = atomFormula X := rfl
    exact hi φ
      (entails_iff_eval.mpr fun v hv ↦ by simp only [hi0] at hv; simp [φ, hv])
      (Entails.refl φ.1)
  · have h1 : i = 1 :=
      Fin.ext (by
        have hi_lt : i.val < 2 := i.isLt
        have : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        simp only [Fin.val_one]
        omega)
    subst h1
    right
    rw [atomPreorder_iff]
    have hi1 : (φs 1).1 = atomFormula Y := by simp [φs]
    let φYX : F := ⟨.or (atomFormula Y) (atomFormula X), hDisj Y X⟩
    exact hi φYX
      (entails_iff_eval.mpr fun v hv ↦ by simp only [hi1] at hv; simp [φYX, hv])
      (entails_iff_eval.mpr fun v hv ↦ by
        simp only [φYX, eval_or, Bool.or_eq_true] at hv
        simp only [φ, eval_or, Bool.or_eq_true]
        exact hv.symm)

/-- Under `(SSC)` and `(Trans)`, each `atomPreorder ... R W` is a total preorder
(`Order.IsPreferenceRel`). -/
theorem atomPreorder_isPreferenceRel [Fintype Φ] {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} (hSSC : SatisfiesSSC hTop R)
    (hTrans : SatisfiesTrans hTop hAtoms hDisj R) (W : Finset Φ) :
    IsPreferenceRel (atomPreorder hTop hAtoms hDisj R W) :=
  ⟨atomPreorder_total hSSC W, fun X Y Z ↦ (satisfiesTrans_iff.mp hTrans) W X Y Z⟩

/-- Under `(SSC)` and `(Trans)`, each `atomPreorder ... R W` extends to a well-order `leW` on
`Finset Φ` preserving both weak and strict comparisons. -/
theorem exists_wellOrder_extending_atomPreorder [Fintype Φ] {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} (hSSC : SatisfiesSSC hTop R)
    (hTrans : SatisfiesTrans hTop hAtoms hDisj R) (W : Finset Φ) :
    ∃ leW : Finset Φ → Finset Φ → Prop,
      IsWellOrderRel leW ∧
      (∀ X Y : Finset Φ, leW X Y → atomPreorder hTop hAtoms hDisj R W X Y) ∧
      (∀ X Y : Finset Φ,
        StrictPart (atomPreorder hTop hAtoms hDisj R W) X Y → StrictPart leW X Y) := by
  obtain ⟨leW, hlin, hweak, hstrict⟩ :=
    exists_isLinearOrder_refining (atomPreorder_isPreferenceRel hSSC hTrans W)
  exact ⟨leW, isWellOrderRel_of_finite hlin, hweak, hstrict⟩

/-- Under `(Cent)` and transitivity of `R`, `φ_W` is `atomPreorder ... R W`-least among all
atoms. -/
theorem atomPreorder_least_of_satisfiesCent {F : Finset (PropFormula Φ)}
    [Fintype Φ] {hTop : (.top : PropFormula Φ) ∈ F} {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} (hCent : SatisfiesCent hTop R)
    (htrans : ∀ a b c : Action F, R a b → R b c → R a c) (W X : Finset Φ) :
    atomPreorder hTop hAtoms hDisj R W W X := by
  rw [atomPreorder_iff, condIndiff_iff]
  have h1 : Indiff R (Action.ifThen hTop (atomFormula W)
      (.doAct ⟨.or (atomFormula W) (atomFormula X), hDisj W X⟩)) (.doAct ⟨.top, hTop⟩) :=
    (satisfiesCent_iff.mp hCent) (atomFormula W) ⟨.or (atomFormula W) (atomFormula X), hDisj W X⟩
      (entails_iff_eval.mpr fun v hv ↦ by simp [hv])
  have h2 : Indiff R (Action.ifThen hTop (atomFormula W) (.doAct ⟨atomFormula W, hAtoms W⟩))
      (.doAct ⟨.top, hTop⟩) :=
    (satisfiesCent_iff.mp hCent) (atomFormula W) ⟨atomFormula W, hAtoms W⟩ (Entails.refl _)
  exact Indiff.trans htrans h1 h2.symm

/-- Under `(SSC)`, `(Trans)`, `(Cent)`, and transitivity of `R`, each `atomPreorder ... R W`
extends to a well-order `leW` on `Finset Φ` with `W` as its `leW`-least element. -/
theorem exists_wellOrder_extending_atomPreorder_with_least [Fintype Φ]
    {F : Finset (PropFormula Φ)} {hTop : (.top : PropFormula Φ) ∈ F}
    {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} (hSSC : SatisfiesSSC hTop R)
    (hTrans : SatisfiesTrans hTop hAtoms hDisj R) (hCent : SatisfiesCent hTop R)
    (htrans : ∀ a b c : Action F, R a b → R b c → R a c) (W : Finset Φ) :
    ∃ leW : Finset Φ → Finset Φ → Prop,
      IsWellOrderRel leW ∧
      (∀ X Y : Finset Φ, leW X Y → atomPreorder hTop hAtoms hDisj R W X Y) ∧
      (∀ X Y : Finset Φ,
        StrictPart (atomPreorder hTop hAtoms hDisj R W) X Y → StrictPart leW X Y) ∧
      (∀ X : Finset Φ, leW W X) := by
  obtain ⟨leW, hlin, hweak, hstrict, hleast⟩ :=
    exists_isLinearOrder_refining_with_least
      (atomPreorder_isPreferenceRel hSSC hTrans W) W
      (atomPreorder_least_of_satisfiesCent hCent htrans W)
  exact ⟨leW, isWellOrderRel_of_finite hlin, hweak, hstrict, hleast⟩

/-- Under `(Canc)`, `(SSC)`, `(Trans)`, and `(Cent)`, each `atomPreorder ... R W` extends to a
well-order `leW` on `Finset Φ` with `W` as its `leW`-least element. -/
theorem exists_wellOrder_extending_atomPreorder_with_least_of_canc [Fintype Φ]
    {F : Finset (PropFormula Φ)} {hTop : (.top : PropFormula Φ) ∈ F}
    {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} (hCanc : SatisfiesCanc R)
    (hSSC : SatisfiesSSC hTop R) (hTrans : SatisfiesTrans hTop hAtoms hDisj R)
    (hCent : SatisfiesCent hTop R) (W : Finset Φ) :
    ∃ leW : Finset Φ → Finset Φ → Prop,
      IsWellOrderRel leW ∧
      (∀ X Y : Finset Φ, leW X Y → atomPreorder hTop hAtoms hDisj R W X Y) ∧
      (∀ X Y : Finset Φ,
        StrictPart (atomPreorder hTop hAtoms hDisj R W) X Y → StrictPart leW X Y) ∧
      (∀ X : Finset Φ, leW W X) :=
  exists_wellOrder_extending_atomPreorder_with_least hSSC hTrans hCent
    (fun _ _ _ ↦ hCanc.trans) W

/-- Given a linear order `le` on `Finset Φ` and a satisfiable formula `φ`, `minAtom` returns the
unique `le`-minimal atom compatible with `φ`. -/
noncomputable def minAtom [Fintype Φ] (le : Finset Φ → Finset Φ → Prop)
    (hle : IsLinearOrder (Finset Φ) le) (φ : PropFormula Φ) (hSat : IsSatisfiable φ) :
    Finset Φ :=
  Classical.choose (existsUnique_least_of_isLinearOrder_finite hle
    (T := (compatibleAtoms φ : Set (Finset Φ))) ((compatibleAtoms_nonempty_iff φ).mpr hSat))

/-- `minAtom` belongs to `compatibleAtoms φ` and is `le`-least among all atoms compatible with
`φ`. -/
theorem minAtom_spec [Fintype Φ] (le : Finset Φ → Finset Φ → Prop)
    (hle : IsLinearOrder (Finset Φ) le) (φ : PropFormula Φ) (hSat : IsSatisfiable φ) :
    minAtom le hle φ hSat ∈ compatibleAtoms φ ∧
      ∀ Y ∈ compatibleAtoms φ, le (minAtom le hle φ hSat) Y :=
  (Classical.choose_spec (existsUnique_least_of_isLinearOrder_finite hle
    (T := (compatibleAtoms φ : Set (Finset Φ)))
    ((compatibleAtoms_nonempty_iff φ).mpr hSat))).1

/-- Characterization of `minAtom`: it equals any `le`-minimal atom compatible with `φ`. -/
theorem minAtom_eq_of_isLeast [Fintype Φ] {le : Finset Φ → Finset Φ → Prop}
    (hle : IsLinearOrder (Finset Φ) le) {φ : PropFormula Φ} (hSat : IsSatisfiable φ)
    {X : Finset Φ} (hX : X ∈ compatibleAtoms φ)
    (hmin : ∀ Y ∈ compatibleAtoms φ, le X Y) :
    minAtom le hle φ hSat = X := by
  have huniq := Classical.choose_spec (existsUnique_least_of_isLinearOrder_finite hle
    (T := (compatibleAtoms φ : Set (Finset Φ))) ((compatibleAtoms_nonempty_iff φ).mpr hSat))
  exact (huniq.2 X ⟨hX, hmin⟩).symm

/-- The atom `atomFormula (minAtom le hle φ hSat)` semantically entails `φ`. -/
theorem minAtom_entails [Fintype Φ] (le : Finset Φ → Finset Φ → Prop)
    (hle : IsLinearOrder (Finset Φ) le) (φ : PropFormula Φ) (hSat : IsSatisfiable φ) :
    Entails (atomFormula (minAtom le hle φ hSat)) φ :=
  (mem_compatibleAtoms_iff _ φ).mp (minAtom_spec le hle φ hSat).1

/-- Any atom `atomFormula Y` entailing `φ` satisfies `le (minAtom le hle φ hSat) Y`. -/
theorem minAtom_le_of_entails [Fintype Φ] (le : Finset Φ → Finset Φ → Prop)
    (hle : IsLinearOrder (Finset Φ) le) {φ : PropFormula Φ} (hSat : IsSatisfiable φ)
    {Y : Finset Φ} (hY : Entails (atomFormula Y) φ) :
    le (minAtom le hle φ hSat) Y :=
  (minAtom_spec le hle φ hSat).2 Y ((mem_compatibleAtoms_iff Y φ).mpr hY)

@[simp]
theorem minAtom_atomFormula [Fintype Φ] (le : Finset Φ → Finset Φ → Prop)
    (hle : IsLinearOrder (Finset Φ) le) (X : Finset Φ)
    (hSat : IsSatisfiable (atomFormula X)) :
    minAtom le hle (atomFormula X) hSat = X := by
  refine minAtom_eq_of_isLeast hle hSat ((mem_compatibleAtoms_iff X _).mpr (Entails.refl _)) ?_
  intro Y hY
  have hYX : Y = X := (entails_atomFormula_atomFormula_iff Y X).mp
    ((mem_compatibleAtoms_iff Y _).mp hY)
  rw [hYX]
  exact hle.refl X

/-- If `W` is `le`-least in `Finset Φ`, then `minAtom le hle .top hSat = W`. -/
theorem minAtom_top_of_least [Fintype Φ] {le : Finset Φ → Finset Φ → Prop}
    (hle : IsLinearOrder (Finset Φ) le) {W : Finset Φ} (hW : ∀ Y : Finset Φ, le W Y)
    (hSat : IsSatisfiable (.top : PropFormula Φ)) :
    minAtom le hle .top hSat = W :=
  minAtom_eq_of_isLeast hle hSat ((mem_compatibleAtoms_iff W .top).mpr (entails_atomFormula_top W))
    fun Y _ ↦ hW Y

/-- Semantically equivalent formulas produce the same `minAtom`. -/
theorem minAtom_eq_of_semEquiv [Fintype Φ] (le : Finset Φ → Finset Φ → Prop)
    (hle : IsLinearOrder (Finset Φ) le) {φ ψ : PropFormula Φ}
    (hEq : SemEquiv φ ψ) (hSatφ : IsSatisfiable φ) (hSatψ : IsSatisfiable ψ) :
    minAtom le hle φ hSatφ = minAtom le hle ψ hSatψ := by
  have hmem : minAtom le hle ψ hSatψ ∈ compatibleAtoms φ := by
    rw [mem_compatibleAtoms_iff]
    exact (minAtom_entails le hle ψ hSatψ).trans
      ((semEquiv_iff_entails_and_entails.mp hEq).2)
  refine minAtom_eq_of_isLeast hle hSatφ hmem fun Y hY ↦ ?_
  apply (minAtom_spec le hle ψ hSatψ).2
  rw [mem_compatibleAtoms_iff] at hY ⊢
  exact hY.trans ((semEquiv_iff_entails_and_entails.mp hEq).1)

/-- Under `(SSC)` and transitivity of `R`, for any linear order `leW` refining
`atomPreorder ... R W` and any satisfiable `φ ∈ F`, `do(φ) ~_W do(φ_{min_{leW}(W, φ)})`. -/
theorem condIndiff_do_minAtom [Fintype Φ] {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} (hSSC : SatisfiesSSC hTop R)
    (htrans : ∀ a b c : Action F, R a b → R b c → R a c)
    (W : Finset Φ) (leW : Finset Φ → Finset Φ → Prop) (hleW : IsLinearOrder (Finset Φ) leW)
    (href : ∀ X Y : Finset Φ, leW X Y → atomPreorder hTop hAtoms hDisj R W X Y)
    (φ : F) (hSat : IsSatisfiable φ.1) :
    CondIndiff hTop R (atomFormula W) (.doAct φ)
      (.doAct ⟨atomFormula (minAtom leW hleW φ.1 hSat), hAtoms _⟩) := by
  classical
  let X : Finset Φ := minAtom leW hleW φ.1 hSat
  let L : List (Finset Φ) := (compatibleAtoms φ.1).toList
  have hL : ∀ Z : Finset Φ, Z ∈ L ↔ Entails (atomFormula Z) φ.1 := fun Z ↦ by simp [L]
  match hlen : L.length with
  | 0 =>
    exfalso
    obtain ⟨Z, hZ⟩ := (compatibleAtoms_nonempty_iff φ.1).mpr hSat
    have hmemL : Z ∈ L := Finset.mem_toList.mpr hZ
    have hpos : 0 < L.length := List.length_pos_of_mem hmemL
    omega
  | m + 1 =>
    let φs : Fin (m + 1) → F := fun i ↦ ⟨atomFormula (L[i.val]'(hlen ▸ i.isLt)), hAtoms _⟩
    have hEq : SemEquiv φ.1 (disjList (List.ofFn fun i ↦ (φs i).1)) := by
      have hsem := semEquiv_disjList_compatibleAtoms φ.1 L hL
      have hlist : List.ofFn (fun i : Fin (m + 1) ↦ (φs i).1) = L.map atomFormula := by
        refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
        simp only [List.getElem_ofFn, List.getElem_map, φs]
      rwa [hlist]
    obtain ⟨i, hi⟩ := (satisfiesSSC_iff.mp hSSC) φ m φs hEq W
    let Xi : Finset Φ := L[i.val]'(hlen ▸ i.isLt)
    have hXi_mem : Xi ∈ compatibleAtoms φ.1 :=
      Finset.mem_toList.mp (List.getElem_mem (hlen ▸ i.isLt))
    have hXi_ent : Entails (atomFormula Xi) φ.1 := (mem_compatibleAtoms_iff Xi φ.1).mp hXi_mem
    have h_phi_Xi : CondIndiff hTop R (atomFormula W) (.doAct φ) (.doAct (φs i)) :=
      hi φ hXi_ent (Entails.refl φ.1)
    have hle_X_Xi : leW X Xi := (minAtom_spec leW hleW φ.1 hSat).2 Xi hXi_mem
    have hpre_X_Xi : atomPreorder hTop hAtoms hDisj R W X Xi := href X Xi hle_X_Xi
    let ψDisj : F := ⟨.or (atomFormula X) (atomFormula Xi), hDisj X Xi⟩
    have hEnt_Xi_disj : Entails (φs i).1 ψDisj.1 :=
      entails_iff_eval.mpr fun v hv ↦ by simp [ψDisj, φs, Xi, hv]
    have hX_ent : Entails (atomFormula X) φ.1 := minAtom_entails leW hleW φ.1 hSat
    have hEnt_disj_phi : Entails ψDisj.1 φ.1 := by
      rw [entails_iff_eval]
      intro v hv
      simp only [ψDisj, eval_or, Bool.or_eq_true] at hv
      rcases hv with hX_v | hXi_v
      · exact entails_iff_eval.mp hX_ent v hX_v
      · exact entails_iff_eval.mp hXi_ent v hXi_v
    have h_disj_Xi : CondIndiff hTop R (atomFormula W) (.doAct ψDisj) (.doAct (φs i)) :=
      hi ψDisj hEnt_Xi_disj hEnt_disj_phi
    exact CondIndiff.trans htrans h_phi_Xi
      (CondIndiff.trans htrans h_disj_Xi.symm (atomPreorder_iff.mp hpre_X_Xi))

/-- Specialization of `condIndiff_do_minAtom` where transitivity of `R` is supplied by
`(Canc)`. -/
theorem condIndiff_do_minAtom_of_canc [Fintype Φ] {F : Finset (PropFormula Φ)}
    {hTop : (.top : PropFormula Φ) ∈ F} {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} (hCanc : SatisfiesCanc R)
    (hSSC : SatisfiesSSC hTop R)
    (W : Finset Φ) (leW : Finset Φ → Finset Φ → Prop) (hleW : IsLinearOrder (Finset Φ) leW)
    (href : ∀ X Y : Finset Φ, leW X Y → atomPreorder hTop hAtoms hDisj R W X Y)
    (φ : F) (hSat : IsSatisfiable φ.1) :
    CondIndiff hTop R (atomFormula W) (.doAct φ)
      (.doAct ⟨atomFormula (minAtom leW hleW φ.1 hSat), hAtoms _⟩) :=
  condIndiff_do_minAtom hSSC (fun _ _ _ ↦ hCanc.trans) W leW hleW href φ hSat

/-- Under `(SSC)`, `(Trans)`, and transitivity of `R`, each `W : Finset Φ` admits a well-order
`leW` extending `atomPreorder ... R W` such that `do(φ) ~_W do(φ_{min_{leW}(W, φ)})` holds for
every satisfiable `φ ∈ F`. -/
theorem exists_wellOrder_extending_atomPreorder_and_minAtom [Fintype Φ]
    {F : Finset (PropFormula Φ)} {hTop : (.top : PropFormula Φ) ∈ F}
    {hAtoms : ∀ X : Finset Φ, atomFormula X ∈ F}
    {hDisj : ∀ X Y : Finset Φ, .or (atomFormula X) (atomFormula Y) ∈ F}
    {R : Action F → Action F → Prop} (hSSC : SatisfiesSSC hTop R)
    (hTrans : SatisfiesTrans hTop hAtoms hDisj R)
    (htrans : ∀ a b c : Action F, R a b → R b c → R a c) (W : Finset Φ) :
    ∃ (leW : Finset Φ → Finset Φ → Prop) (hleW : IsWellOrderRel leW),
      (∀ X Y : Finset Φ, leW X Y → atomPreorder hTop hAtoms hDisj R W X Y) ∧
      ∀ (φ : F) (hSat : IsSatisfiable φ.1),
        CondIndiff hTop R (atomFormula W) (.doAct φ)
          (.doAct ⟨atomFormula (minAtom leW ((isWellOrderRel_def _).mp hleW).1 φ.1 hSat),
            hAtoms _⟩) := by
  obtain ⟨leW, hwo, href, _⟩ := exists_wellOrder_extending_atomPreorder hSSC hTrans W
  exact ⟨leW, hwo, href,
    fun φ hSat ↦ condIndiff_do_minAtom hSSC htrans W leW ((isWellOrderRel_def _).mp hwo).1 href
      φ hSat⟩

end SelectionWellOrderLemmas

end Papers.arxiv_2106_11494

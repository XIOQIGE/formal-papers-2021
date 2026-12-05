module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Peñaloza, "An Upper Bound for
   Provenance in ELHr", arXiv:2108.12774, https://arxiv.org/abs/2108.12774. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12774.WeightedAutomaton
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Section 4 Examples and Source-Note Counterexamples

This module formalizes Examples 1–2 (`exa:treerun` and Table 2, `main.tex:964-1005, 1089-1117`)
together with compiling counterexamples under standard Lean axioms documenting the three
repairable Section 4 source discrepancies in `arXiv:2108.12774`.

## Main definitions

* `example1TBox`: the five-axiom normalized TBox of Example 1 (`main.tex:966-969`).

## Main results

* `example1_entails_AD_wuv`, `example1_entails_AB_xvy`, `example1_entails_AD_xvywu`,
  `example1_not_entails_AB_v`: verified provenance entailments and non-entailment for Example 1.
* `literal_exitWeight_unsound`: counterexample showing `f(A ⊑ ⊤) = {ε}` (`main.tex:930`) is
  unsound under the Section 2 semantics `⊤^I = Δ^I × {1^I}`.
* `literal_thm1_ne_eps_counterexample`: counterexample showing `≠ {ε}` in Theorem 1
  (`main.tex:996`) is a typo for `≠ ∅` (fails for tautology `A₀ ⊑ A₀` with monomial `1`).
* `literal_rule8_asymmetric_incomplete`: counterexample showing literal asymmetric Rule 8
  (`main.tex:948`) is incomplete once `f(A ⊑ ⊤) = {ε}` is removed.
-/

public section

namespace Papers.arxiv_2108_12774

/-! ### Examples 1 and 2 (`exa:treerun` and Table 2, `main.tex:964-1005, 1089-1117`) -/

/-- The five-axiom normalized TBox from Example 1 (`main.tex:966-969`):
`{(B ⊓ C ⊑ D, u), (⊤ ⊑ B, v), (A ⊑ C, w), (A ⊑ ∃R, x), (∃R.B ⊑ B, y)}`
with `A=0, B=1, C=2, D=3`, `R=0`, `u=0, v=1, w=2, x=3, y=4`. -/
@[expose] def example1TBox : NormTBox :=
  [ (.andSub (some 1) (some 2) 3, some 0),
    (.subConcept none 1, some 1),
    (.subConcept (some 0) 2, some 2),
    (.subExists (some 0) 0, some 3),
    (.existsSub 0 (some 1) 1, some 4) ]

theorem example1_entails_AD_wuv :
    NormEntails example1TBox (.gci (.name 0) (.name 3)) ({2, 0, 1} : TrioMonomial) := by
  rw [normEntails_iff, entails_iff]
  intro I hI
  rw [I.models_iff] at hI
  have h1 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, example1TBox, List.mem_cons]
    left; rfl))
  have h2 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, example1TBox, List.mem_cons]
    right; left; rfl))
  have h3 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, example1TBox, List.mem_cons]
    right; right; left; rfl))
  rw [I.satisfies_gci_iff]
  intro d n hd
  have hC : I.evalConcept (.name 2) d (I.interpMon (n * ⟨{2}⟩)) := by
    have := (I.evalRhs_name _ _ _).mp (h3 d n hd)
    simpa using (I.evalConcept_name _ _ _).mpr this
  have hB : I.evalConcept (.name 1) d (I.interpMon ⟨{1}⟩) := by
    have := (I.evalRhs_name _ _ _).mp (h2 d 1 ((I.evalConcept_top _ _).mpr rfl))
    simpa using (I.evalConcept_name _ _ _).mpr this
  have hAnd : I.evalConcept (.and (.name 1) (.name 2)) d
      (I.interpMon ((⟨{1}⟩ : TrioMon) * (n * ⟨{2}⟩))) :=
    (I.evalConcept_and_iff _ _ _ _).mpr ⟨_, _, rfl, hB, hC⟩
  have hD := h1 d _ hAnd
  have hEq : (⟨{1}⟩ : TrioMon) * (n * ⟨{2}⟩) * ⟨{0}⟩ = n * ⟨{2, 0, 1}⟩ := by
    ext x
    simp [TrioMon.mul_vars]
    tauto
  simpa [hEq] using hD

theorem example1_entails_AB_xvy :
    NormEntails example1TBox (.gci (.name 0) (.name 1)) ({3, 1, 4} : TrioMonomial) := by
  rw [normEntails_iff, entails_iff]
  intro I hI
  rw [I.models_iff] at hI
  have h2 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, example1TBox, List.mem_cons]
    right; left; rfl))
  have h4 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, example1TBox, List.mem_cons]
    right; right; right; left; rfl))
  have h5 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, example1TBox, List.mem_cons]
    right; right; right; right; left; rfl))
  rw [I.satisfies_gci_iff]
  intro d n hd
  rcases (I.evalRhs_existsSome_iff _ _ _).mp (h4 d n hd) with ⟨e, hde⟩
  have heB : I.evalConcept (.name 1) e (I.interpMon ⟨{1}⟩) := by
    have := (I.evalRhs_name _ _ _).mp (h2 e 1 ((I.evalConcept_top _ _).mpr rfl))
    simpa using (I.evalConcept_name _ _ _).mpr this
  have hde' : I.role 0 d e (I.interpMon (n * ⟨{3}⟩)) := by
    simpa using hde
  have hEx : I.evalConcept (.existsRole 0 (.name 1)) d
      (I.interpMon ((n * ⟨{3}⟩) * ⟨{1}⟩)) :=
    (I.evalConcept_existsRole_iff _ _ _ _).mpr ⟨e, _, _, rfl, hde', heB⟩
  have hB := h5 d _ hEx
  have hEq : n * ⟨{3}⟩ * ⟨{1}⟩ * ⟨{4}⟩ = n * ⟨{3, 1, 4}⟩ := by
    ext x
    simp [TrioMon.mul_vars]
  simpa [hEq] using hB

theorem example1_entails_AD_xvywu :
    NormEntails example1TBox (.gci (.name 0) (.name 3)) ({3, 1, 4, 2, 0} : TrioMonomial) := by
  rw [normEntails_iff, entails_iff]
  intro I hI
  have hAB := (I.satisfies_gci_iff _ _ _).mp
    ((entails_iff _ _ _).mp ((normEntails_iff _ _ _).mp example1_entails_AB_xvy) I hI)
  rw [I.models_iff] at hI
  have h1 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, example1TBox, List.mem_cons]
    left; rfl))
  have h3 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, example1TBox, List.mem_cons]
    right; right; left; rfl))
  rw [I.satisfies_gci_iff]
  intro d n hd
  have hB : I.evalConcept (.name 1) d (I.interpMon (n * ⟨{3, 1, 4}⟩)) :=
    (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp (hAB d n hd))
  have hC : I.evalConcept (.name 2) d (I.interpMon (n * ⟨{2}⟩)) := by
    have := (I.evalRhs_name _ _ _).mp (h3 d n hd)
    simpa using (I.evalConcept_name _ _ _).mpr this
  have hAnd : I.evalConcept (.and (.name 1) (.name 2)) d
      (I.interpMon ((n * ⟨{3, 1, 4}⟩) * (n * ⟨{2}⟩))) :=
    (I.evalConcept_and_iff _ _ _ _).mpr ⟨_, _, rfl, hB, hC⟩
  have hD := h1 d _ hAnd
  have hEq : (n * ⟨{3, 1, 4}⟩) * (n * ⟨{2}⟩) * ⟨{0}⟩ = n * ⟨{3, 1, 4, 2, 0}⟩ := by
    ext x
    simp [TrioMon.mul_vars]
    tauto
  simpa [hEq] using hD

/-- In Example 1 (`main.tex:1004, 1108`), `T_exa ⊭ (A ⊑ B, v)` under the Section 2 semantics
`⊤^I = Δ^I × {1^I}`, contrasting with the unsound `v ∈ wt₁(A ⊑ B)` produced by `f(A ⊑ ⊤) = {ε}`. -/
theorem example1_not_entails_AB_v :
    ¬ NormEntails example1TBox (.gci (.name 0) (.name 1)) ({1} : TrioMonomial) := by
  intro hent
  let z : TrioMon := ⟨{99}⟩
  let I : AnnotatedInterp.{0, 0, 0} TrioMon :=
    { dom := Unit
      nonempty_dom := ⟨()⟩
      monDom := TrioMon
      interpMon := id
      interpMon_inj := Function.injective_id
      concept := fun A _ μ =>
        match A with
        | 0 => μ = z
        | 1 => μ = ⟨{1}⟩ ∨ μ = ⟨{99, 3, 1, 4}⟩
        | 2 => μ = ⟨{99, 2}⟩
        | 3 => μ = ⟨{99, 2, 1, 0}⟩ ∨ μ = ⟨{99, 3, 1, 4, 2, 0}⟩
        | _ => False
      role := fun R _ _ μ => R = 0 ∧ μ = ⟨{99, 3}⟩ }
  have hmod : I.Models Annotation.toTrioMon example1TBox.toTBox := by
    rw [I.models_iff]
    intro p hp
    simp only [example1TBox, NormTBox.toTBox_cons, NormTBox.toTBox_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [NormAxiom.toAxiom_andSub, OptConcept.toExpr_some, OptConcept.toExpr_some,
        I.satisfies_gci_iff]
      intro _ n hn
      rcases (I.evalConcept_and_iff _ _ _ _).mp hn with ⟨m₁, m₂, rfl, hm₁, hm₂⟩
      have hm₁' := (I.evalConcept_name _ _ _).mp hm₁
      have hm₂' := (I.evalConcept_name _ _ _).mp hm₂
      simp only [I, id_eq] at hm₁' hm₂'
      rw [I.evalRhs_name]
      rcases hm₁' with rfl | rfl <;> rw [hm₂']
      · left; ext x; simp [I]; tauto
      · right; ext x; simp [I]
    · rw [NormAxiom.toAxiom_subConcept, OptConcept.toExpr_none, I.satisfies_gci_iff]
      intro _ n hn
      have hn1 : n = 1 := (I.evalConcept_top _ _).mp hn
      subst hn1
      rw [I.evalRhs_name]
      left
      simp [I]
    · rw [NormAxiom.toAxiom_subConcept, OptConcept.toExpr_some, I.satisfies_gci_iff]
      intro _ n hn
      have hnz : n = z := (I.evalConcept_name _ _ _).mp hn
      subst hnz
      rw [I.evalRhs_name]
      ext x
      simp [I, z]
    · rw [NormAxiom.toAxiom_subExists, OptConcept.toExpr_some, I.satisfies_gci_iff]
      intro _ n hn
      have hnz : n = z := (I.evalConcept_name _ _ _).mp hn
      subst hnz
      refine (I.evalRhs_existsSome_iff _ _ _).mpr ⟨(), rfl, ?_⟩
      ext x
      simp [I, z]
    · rw [NormAxiom.toAxiom_existsSub, OptConcept.toExpr_some, I.satisfies_gci_iff]
      intro _ n hn
      rcases (I.evalConcept_existsRole_iff _ _ _ _).mp hn with ⟨_, m₁, m₂, rfl, hm₁, hm₂⟩
      rcases hm₁ with ⟨_, rfl⟩
      have hm₂' := (I.evalConcept_name _ _ _).mp hm₂
      simp only [I, id_eq] at hm₂'
      rw [I.evalRhs_name]
      right
      rcases hm₂' with rfl | rfl
      · ext x; simp [I]
      · ext x; simp [I]
  have hsat := (I.satisfies_gci_iff _ _ _).mp
    ((entails_iff _ _ _).mp ((normEntails_iff _ _ _).mp hent) I hmod)
  have hres := (I.evalRhs_name _ _ _).mp (hsat () z ((I.evalConcept_name _ _ _).mpr rfl))
  simp only [I, id_eq] at hres
  rcases hres with h1 | h2
  · have h99 : (99 : ℕ) ∈ (z * ⟨{1}⟩).vars := by simp [z, TrioMon.mul_vars]
    rw [h1] at h99
    simp at h99
  · have h3 : (3 : ℕ) ∈ (⟨{99, 3, 1, 4}⟩ : TrioMon).vars := by simp
    rw [← h2] at h3
    simp [z, TrioMon.mul_vars] at h3

/-! ### Counterexamples for Literal Section 4 Automaton Definitions -/

/-- **Source Note A (`main.tex:930`, `thm:aut:prov`)**: Under the literal Section 2 semantics
`⊤^I = Δ^I × {1^I}`, assigning `f(A ⊑ ⊤) = {ε}` makes `elhrWTALiteral` unsound: for
`T = [(⊤ ⊑ B₀, v)]` (`A₀ ≠ B₀`), `elhrWTALiteral` has a depth-1 run of weight `{[v]} ≠ {[ ]}`,
yet `T ⊭ (A₀ ⊑ B₀, v)`. -/
theorem literal_exitWeight_unsound :
    let T : NormTBox := [(.subConcept none 1, some 0)]
    (∃ ρ : KRun (CommState (conceptsOf T 0 1) (rolesOf T)) 5,
      ρ.root = commInitState T 0 1 ∧
      (elhrWTALiteral T 0 1).runWeight ρ = {[0]} ∧
      (elhrWTALiteral T 0 1).runWeight ρ ≠ {[]}) ∧
    ¬ NormEntails T (.gci (.name 0) (.name 1)) ({0} : TrioMonomial) := by
  intro T
  constructor
  · let q0 : CommState (conceptsOf T 0 1) (rolesOf T) := commInitState T 0 1
    let q1 : CommState (conceptsOf T 0 1) (rolesOf T) :=
      .subConcept (some ⟨0, mem_conceptsOf_left T 0 1⟩) none
    let q2 : CommState (conceptsOf T 0 1) (rolesOf T) :=
      .subConcept none (some ⟨1, mem_conceptsOf_right T 0 1⟩)
    let ρ : KRun (CommState (conceptsOf T 0 1) (rolesOf T)) 5 :=
      .node q0 ![.leaf q1, .leaf q2, .leaf .box, .leaf .box, .leaf .box]
    have hrun : (elhrWTALiteral T 0 1).runWeight ρ = {[0]} := by
      apply Language.ext
      intro w
      simp only [ρ, WTA.runWeight_node, Language.mem_mul]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        rw [hu.1, List.nil_append]
        rw [mem_finProd_language] at hv
        rcases hv with ⟨ws, hws, rfl⟩
        have hw0 : ws 0 = [] := by
          rcases hws 0 with ⟨_, _, _, hq, _⟩ | ⟨h, _⟩
          · simp [q1] at hq
          · exact h
        have hw1 : ws 1 = [0] := by
          rcases hws 1 with ⟨_, _, hmem, _, hEq⟩ | ⟨_, ht⟩
          · simp only [T, List.mem_singleton, Prod.mk.injEq] at hmem
            rw [hmem.2] at hEq; exact hEq
          · simp only [q2, isTautStateLiteral_subConcept_iff] at ht
            rcases ht with h | h <;> cases h
        have hw2 : ws 2 = [] := by
          rcases hws 2 with ⟨_, _, _, hq, _⟩ | ⟨h, _⟩
          · simp at hq
          · exact h
        have hw3 : ws 3 = [] := by
          rcases hws 3 with ⟨_, _, _, hq, _⟩ | ⟨h, _⟩
          · simp at hq
          · exact h
        have hw4 : ws 4 = [] := by
          rcases hws 4 with ⟨_, _, _, hq, _⟩ | ⟨h, _⟩
          · simp at hq
          · exact h
        have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
        rw [hfr]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          hw0, hw1, hw2, hw3, hw4, List.append_nil, List.nil_append]
        rfl
      · intro hw
        have hweq : w = [0] := hw
        subst hweq
        have hroots : (fun i : Fin 5 =>
            ((![KRun.leaf (k := 5) q1, KRun.leaf (k := 5) q2, KRun.leaf (k := 5) .box,
              KRun.leaf (k := 5) .box, KRun.leaf (k := 5) .box] :
              Fin 5 → KRun _ 5) i).root) = ![q1, q2, .box, .box, .box] := by
          funext i; fin_cases i <;> rfl
        refine ⟨[], ⟨rfl, by rw [hroots]; exact Table1Rule.r4 _ none _⟩, [0], ?_, rfl⟩
        rw [mem_finProd_language]
        refine ⟨![[], [0], [], [], []], fun i => ?_, rfl⟩
        fin_cases i
        · exact Or.inr ⟨rfl, Or.inr rfl⟩
        · exact Or.inl ⟨.subConcept none 1, some 0, by simp [T], rfl, rfl⟩
        · exact Or.inr ⟨rfl, trivial⟩
        · exact Or.inr ⟨rfl, trivial⟩
        · exact Or.inr ⟨rfl, trivial⟩
    refine ⟨ρ, rfl, hrun, ?_⟩
    rw [hrun]
    intro heq
    have hmem : ([0] : List ℕ) ∈ ({[]} : Language ℕ) := by rw [← heq]; rfl
    exact List.cons_ne_nil 0 [] hmem
  · intro hent
    let I : AnnotatedInterp.{0, 0, 0} TrioMon :=
      { dom := Unit
        nonempty_dom := ⟨()⟩
        monDom := TrioMon
        interpMon := id
        interpMon_inj := Function.injective_id
        concept := fun A _ μ =>
          match A with
          | 0 => μ = ⟨{99}⟩
          | 1 => μ = ⟨{0}⟩
          | _ => False
        role := fun _ _ _ _ => False }
    have hmod : I.Models Annotation.toTrioMon T.toTBox := by
      rw [I.models_iff]
      intro p hp
      simp only [T, NormTBox.toTBox_cons, NormTBox.toTBox_nil, List.mem_singleton] at hp
      subst hp
      rw [NormAxiom.toAxiom_subConcept, OptConcept.toExpr_none, I.satisfies_gci_iff]
      intro _ n hn
      have hn1 : n = 1 := (I.evalConcept_top _ _).mp hn
      subst hn1
      rw [I.evalRhs_name]
      simp [I]
    have hsat := (I.satisfies_gci_iff _ _ _).mp
      ((entails_iff _ _ _).mp ((normEntails_iff _ _ _).mp hent) I hmod)
    have hres : (⟨{99}⟩ : TrioMon) * ⟨{0}⟩ = ⟨{0}⟩ :=
      (I.evalRhs_name _ _ _).mp (hsat () ⟨{99}⟩ ((I.evalConcept_name _ _ _).mpr rfl))
    have h99 : (99 : ℕ) ∈ ((⟨{99}⟩ : TrioMon) * ⟨{0}⟩).vars := by simp [TrioMon.mul_vars]
    rw [hres] at h99
    simp at h99

/-- **Source Note B (`main.tex:996`, `thm:aut:prov`)**: For `T = []` and `A₀ = B₀ = 0`,
`T ⊨ (A₀ ⊑ A₀, 1)` holds, yet no run `ρ` of `elhrWTA [] 0 0` satisfies
`runWeight ρ = {w} ≠ {[]}` with `trioRep w = ∅`, showing `≠ {ε}` in `main.tex:996` is a typo
for `≠ ∅`. -/
theorem literal_thm1_ne_eps_counterexample :
    NormEntails ([] : NormTBox) (.gci (.name 0) (.name 0)) (∅ : TrioMonomial) ∧
    ¬ ∃ ρ : KRun (CommState (conceptsOf [] 0 0) (rolesOf [])) 5,
        ∃ w : List ℕ,
          (elhrWTA [] 0 0).runWeight ρ = {w} ∧
          (elhrWTA [] 0 0).runWeight ρ ≠ {[]} ∧
          trioRep w = ∅ := by
  constructor
  · rw [normEntails_iff, entails_iff]
    intro I _
    rw [I.satisfies_gci_iff]
    intro d n hdn
    have h1 : (⟨∅⟩ : TrioMon) = 1 := rfl
    rw [h1, mul_one]
    exact (I.evalRhs_name _ _ _).mpr ((I.evalConcept_name _ _ _).mp hdn)
  · rintro ⟨ρ, w, hwt, hne, hrep⟩
    have hw_nil : w = [] := by
      cases w with
      | nil => rfl
      | cons a t =>
        have ha : a ∈ trioRep (a :: t) := by simp
        rw [hrep] at ha
        simp at ha
    subst hw_nil
    exact hne hwt

/-- **Source Note C (`main.tex:948`, Table 1 Rule 8)**: With sound exit weights (`IsTautState`),
the literal asymmetric Rule 8 (`(A ⊑ C, A ⊓ B ⊑ C, ⊤ ⊑ B, □, □, □)`) is incomplete: for
`T = [(B ⊓ A₀ ⊑ B₀, u), (⊤ ⊑ B, v)]` (`A₀=0, B=1, B₀=2`), `T ⊨ (A₀ ⊑ B₀, uv)` holds, yet
`elhrWTAAsym` derives NO run for `A₀ ⊑ B₀` (`(elhrWTAAsym T 0 2).behaviour = 0`). -/
theorem literal_rule8_asymmetric_incomplete :
    let T : NormTBox := [(.andSub (some 1) (some 0) 2, some 0), (.subConcept none 1, some 1)]
    NormEntails T (.gci (.name 0) (.name 2)) ({0, 1} : TrioMonomial) ∧
    (elhrWTAAsym T 0 2).behaviour = 0 := by
  intro T
  constructor
  · rw [normEntails_iff, entails_iff]
    intro I hI
    rw [I.models_iff] at hI
    have h1 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
      simp only [NormTBox.toTBox_cons, T, List.mem_cons]; left; rfl))
    have h2 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
      simp only [NormTBox.toTBox_cons, T, List.mem_cons]; right; left; rfl))
    rw [I.satisfies_gci_iff]
    intro d n hd
    have hB : I.evalConcept (.name 1) d (I.interpMon ⟨{1}⟩) := by
      have := (I.evalRhs_name _ _ _).mp (h2 d 1 ((I.evalConcept_top _ _).mpr rfl))
      simpa using (I.evalConcept_name _ _ _).mpr this
    have hAnd : I.evalConcept (.and (.name 1) (.name 0)) d
        (I.interpMon ((⟨{1}⟩ : TrioMon) * n)) :=
      (I.evalConcept_and_iff _ _ _ _).mpr ⟨_, _, rfl, hB, hd⟩
    have hC := h1 d _ hAnd
    have hEq : (⟨{1}⟩ : TrioMon) * n * ⟨{0}⟩ = n * ⟨{0, 1}⟩ := by
      ext x
      simp [TrioMon.mul_vars]
      tauto
    simpa [hEq] using hC
  · have hinv : ∀ (ρ : KRun (CommState (conceptsOf T 0 2) (rolesOf T)) 5) (w : List ℕ),
        w ∈ (elhrWTAAsym T 0 2).runWeight ρ →
        match ρ.root with
        | .subConcept l r => l = r ∨ (l = none ∧ optSubToConcept r = some 1)
        | .andSub l₁ l₂ r =>
            optSubToConcept l₁ = some 1 ∧ optSubToConcept l₂ = some 0 ∧ r.val = 2
        | .box => True
        | _ => False := by
      intro ρ
      induction ρ with
      | leaf q =>
        intro w hw
        rcases hw with ⟨ax, ann, hmem, hq, _⟩ | ⟨_, ht⟩
        · simp only [T, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · cases q with
            | andSub l₁ l₂ r =>
              simp only [CommState.toNormAxiom?_andSub, Option.some.injEq,
                NormAxiom.andSub.injEq] at hq
              exact hq
            | subConcept _ r => cases r <;> simp at hq
            | _ => simp at hq
          · cases q with
            | subConcept l r =>
              cases r with
              | none => simp at hq
              | some c =>
                simp only [CommState.toNormAxiom?_subConcept_some, Option.some.injEq,
                  NormAxiom.subConcept.injEq] at hq
                right
                refine ⟨?_, by simp [hq.2]⟩
                cases l with
                | none => rfl
                | some a => simp at hq
            | _ => simp at hq
        · cases q with
          | box => trivial
          | subConcept l r => exact Or.inl ht
          | roleSub r _ =>
            exact (by simp [T] : r.val ∉ rolesOf T) r.property
          | _ => cases ht
      | node q ch ih =>
        intro w hw
        simp only [WTA.runWeight_node] at hw
        rw [Language.mem_mul] at hw
        rcases hw with ⟨u, hu, v, hv, rfl⟩
        rw [mem_finProd_language] at hv
        rcases hv with ⟨ws, hws, _⟩
        have hch : ∀ i : Fin 5, _ := fun i => ih i (ws i) (hws i)
        rcases hu with ⟨_, hrule⟩
        generalize hcs : (fun i => (ch i).root) = cs at hrule
        have hci : ∀ i : Fin 5, (ch i).root = cs i := fun i => congrFun hcs i
        cases hrule with
        | r1 r₁ _ _ =>
          exact ((by simp [T] : r₁.val ∉ rolesOf T) r₁.property).elim
        | r2 r _ _ =>
          exact ((by simp [T] : r.val ∉ rolesOf T) r.property).elim
        | r3 _ r _ =>
          exact ((by simp [T] : r.val ∉ rolesOf T) r.property).elim
        | r5 _ _ r =>
          exact ((by simp [T] : r.val ∉ rolesOf T) r.property).elim
        | r7 r _ _ _ _ _ =>
          exact ((by simp [T] : r.val ∉ rolesOf T) r.property).elim
        | r9 _ s _ _ _ _ =>
          exact ((by simp [T] : s.val ∉ rolesOf T) s.property).elim
        | r10 _ _ r _ =>
          exact ((by simp [T] : r.val ∉ rolesOf T) r.property).elim
        | r4 a b c =>
          have h0 := hch 0; rw [hci 0] at h0
          have h1 := hch 1; rw [hci 1] at h1
          rcases h0 with rfl | ⟨rfl, hb⟩
          · exact h1
          · rcases h1 with rfl | ⟨hb', _⟩
            · exact Or.inr ⟨rfl, hb⟩
            · rw [hb'] at hb; simp at hb
        | r6 a b₁ b₂ c =>
          have h0 := hch 0; rw [hci 0] at h0
          have h1 := hch 1; rw [hci 1] at h1
          have h2 := hch 2; rw [hci 2] at h2
          rcases h2 with ⟨hb1, hb2, _⟩
          rcases h0 with rfl | ⟨rfl, _⟩
          · rcases h1 with h1eq | ⟨ha, _⟩
            · rw [h1eq] at hb1; rw [hb1] at hb2; cases hb2
            · rw [ha] at hb1; simp at hb1
          · rcases h1 with h1eq | ⟨_, hb2'⟩
            · rw [← h1eq] at hb2; simp at hb2
            · rw [hb2'] at hb2; cases hb2
        | r8l a b c =>
          have h0 := hch 0; rw [hci 0] at h0
          have h1 := hch 1; rw [hci 1] at h1
          rcases h0 with ⟨_, hb0, _⟩
          rcases h1 with h1eq | ⟨_, hb1⟩
          · rw [← h1eq] at hb0; simp at hb0
          · rw [hb1] at hb0; cases hb0
        | r8r hfalse => cases hfalse
    apply Language.ext
    intro w
    constructor
    · intro hw
      rw [WTA.mem_behaviour_iff] at hw
      rcases hw with ⟨q, hqinit, ρ, hroot, hrun⟩
      have hinv_r := hinv ρ w hrun
      have hqeq : q = commInitState T 0 2 := hqinit
      rw [hroot, hqeq] at hinv_r
      rcases hinv_r with heq | ⟨hnone, _⟩
      · have h02 : (0 : ℕ) = 2 := congrArg (fun o => (optSubToConcept o).getD 99) heq
        omega
      · cases hnone
    · exact False.elim

end Papers.arxiv_2108_12774

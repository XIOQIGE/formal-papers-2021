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

public import Papers.arxiv_2108_12774.NonCommutative

/-!
# Section 6 Examples and Source-Note Counterexamples

This module formalizes Example 3 (`main.tex:1175-1187`) together with compiling counterexamples
under standard Lean axioms documenting the Section 6 non-commutative left-absorbing source notes
(right- vs. left-multiplication convention and prefix absorption).

## Main definitions

* `example3TBox`: the two-axiom TBox of Example 3 (`main.tex:1175-1179`).

## Main results

* `example3_entails_mn`, `example3_not_entails_nm`: verification of Example 3.
* `literal_leftMul_reverses_example3`: counterexample showing literal left-multiplication
  (`main.tex:774-777`) reverses Example 3 (`nm` entailed, `mn` not entailed).
* `noncomm_prefix_absorption_example`: example showing prefix absorption (`k * (u * k * v) * w =
  k * u * v * w`) in non-commutative left-absorbing $\mathcal{ELH}^r$.
-/

public section

namespace Papers.arxiv_2108_12774

/-- The 2-axiom TBox of Example 3 (`main.tex:1175-1179`): `{(A ⊑ B, m), (B ⊑ C, n)}` with
`A=0, B=1, C=2`, `m=0, n=1`. -/
@[expose] def example3TBox : NormTBox :=
  [ (.subConcept (some 0) 1, some 0),
    (.subConcept (some 1) 2, some 1) ]

/-- **Example 3 (positive)**: `{(A ⊑ B, m), (B ⊑ C, n)} ⊨_LA (A ⊑ C, mn)`. -/
theorem example3_entails_mn :
    NormEntailsLA example3TBox (.gci (.name 0) (.name 2))
      (LeftAbsorbMonomial.var 0 * LeftAbsorbMonomial.var 1) := by
  rw [normEntailsLA_iff, entailsLA_iff]
  intro I hI
  rw [I.models_iff] at hI
  have h1 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, example3TBox, List.mem_cons]; left; rfl))
  have h2 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, example3TBox, List.mem_cons]; right; left; rfl))
  rw [I.satisfies_gci_iff]
  intro d k hk
  have hB : I.evalConcept (.name 1) d (I.interpMon (k * LeftAbsorbMonomial.var 0)) := by
    simpa using
      (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp (h1 d k hk))
  have hC := h2 d (k * LeftAbsorbMonomial.var 0) hB
  simpa [mul_assoc] using hC

/-- **Example 3 (negative)**: `{(A ⊑ B, m), (B ⊑ C, n)} ⊭_LA (A ⊑ C, nm)`. -/
theorem example3_not_entails_nm :
    ¬ NormEntailsLA example3TBox (.gci (.name 0) (.name 2))
      (LeftAbsorbMonomial.var 1 * LeftAbsorbMonomial.var 0) := by
  intro hent
  let I : AnnotatedInterp.{0, 0, 0} LeftAbsorbMonomial :=
    { dom := Unit
      nonempty_dom := ⟨()⟩
      monDom := LeftAbsorbMonomial
      interpMon := id
      interpMon_inj := Function.injective_id
      concept := fun A _ μ =>
        match A with
        | 0 => μ = 1
        | 1 => μ = LeftAbsorbMonomial.var 0
        | 2 => μ = LeftAbsorbMonomial.var 0 * LeftAbsorbMonomial.var 1
        | _ => False
      role := fun _ _ _ _ => False }
  have hmod : I.Models Annotation.toLA example3TBox.toTBox := by
    rw [I.models_iff]
    intro p hp
    simp only [example3TBox, NormTBox.toTBox_cons, NormTBox.toTBox_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [NormAxiom.toAxiom_subConcept, OptConcept.toExpr_some, I.satisfies_gci_iff]
      intro _ k hk
      have hk1 : k = 1 := (I.evalConcept_name _ _ _).mp hk
      subst hk1
      rw [I.evalRhs_name]
      simp [I]
    · rw [NormAxiom.toAxiom_subConcept, OptConcept.toExpr_some, I.satisfies_gci_iff]
      intro _ k hk
      have hk0 : k = LeftAbsorbMonomial.var 0 := (I.evalConcept_name _ _ _).mp hk
      subst hk0
      rw [I.evalRhs_name]
      rfl
  have hsat := (I.satisfies_gci_iff _ _ _).mp
    ((entailsLA_iff _ _ _).mp ((normEntailsLA_iff _ _ _).mp hent) I hmod)
  have hres := (I.evalRhs_name _ _ _).mp (hsat () 1 ((I.evalConcept_name _ _ _).mpr rfl))
  have hword := congrArg LeftAbsorbMonomial.word hres
  simp [I, LeftAbsorbMonomial.mul_word, firstOcc_cons] at hword

/-- **Source Note D1 (`main.tex:774-777, 1175-1179`)**: Under literal left-multiplication
(`EntailsLALeft`), Example 3 entails `nm` and does NOT entail `mn` (opposite of `main.tex:1177`). -/
theorem literal_leftMul_reverses_example3 :
    EntailsLALeft example3TBox.toTBox (.gci (.name 0) (.name 2))
      (LeftAbsorbMonomial.var 1 * LeftAbsorbMonomial.var 0) ∧
    ¬ EntailsLALeft example3TBox.toTBox (.gci (.name 0) (.name 2))
      (LeftAbsorbMonomial.var 0 * LeftAbsorbMonomial.var 1) := by
  constructor
  · rw [entailsLALeft_iff]
    intro I hI
    rw [I.modelsLeft_iff] at hI
    have h1 := (I.satisfiesLeft_gci_iff _ _ _).mp (hI _ (by
      simp only [NormTBox.toTBox_cons, example3TBox, List.mem_cons]; left; rfl))
    have h2 := (I.satisfiesLeft_gci_iff _ _ _).mp (hI _ (by
      simp only [NormTBox.toTBox_cons, example3TBox, List.mem_cons]; right; left; rfl))
    rw [I.satisfiesLeft_gci_iff]
    intro d k hk
    have hB : I.evalConcept (.name 1) d (I.interpMon (LeftAbsorbMonomial.var 0 * k)) := by
      simpa using
        (I.evalConcept_name _ _ _).mpr ((I.evalRhs_name _ _ _).mp (h1 d k hk))
    have hC := h2 d (LeftAbsorbMonomial.var 0 * k) hB
    simpa [mul_assoc] using hC
  · intro hent
    let I : AnnotatedInterp.{0, 0, 0} LeftAbsorbMonomial :=
      { dom := Unit
        nonempty_dom := ⟨()⟩
        monDom := LeftAbsorbMonomial
        interpMon := id
        interpMon_inj := Function.injective_id
        concept := fun A _ μ =>
          match A with
          | 0 => μ = 1
          | 1 => μ = LeftAbsorbMonomial.var 0
          | 2 => μ = LeftAbsorbMonomial.var 1 * LeftAbsorbMonomial.var 0
          | _ => False
        role := fun _ _ _ _ => False }
    have hmod : I.ModelsLeft Annotation.toLA example3TBox.toTBox := by
      rw [I.modelsLeft_iff]
      intro p hp
      simp only [example3TBox, NormTBox.toTBox_cons, NormTBox.toTBox_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [NormAxiom.toAxiom_subConcept, OptConcept.toExpr_some, I.satisfiesLeft_gci_iff]
        intro _ k hk
        have hk1 : k = 1 := (I.evalConcept_name _ _ _).mp hk
        subst hk1
        rw [I.evalRhs_name]
        simp [I]
      · rw [NormAxiom.toAxiom_subConcept, OptConcept.toExpr_some, I.satisfiesLeft_gci_iff]
        intro _ k hk
        have hk0 : k = LeftAbsorbMonomial.var 0 := (I.evalConcept_name _ _ _).mp hk
        subst hk0
        rw [I.evalRhs_name]
        rfl
    have hsat := (I.satisfiesLeft_gci_iff _ _ _).mp ((entailsLALeft_iff _ _ _).mp hent I hmod)
    have hres := (I.evalRhs_name _ _ _).mp (hsat () 1 ((I.evalConcept_name _ _ _).mpr rfl))
    have hword := congrArg LeftAbsorbMonomial.word hres
    simp [I, LeftAbsorbMonomial.mul_word, firstOcc_cons] at hword

/-- **Source Note D2 (Section 5 prefix absorption)**: For
`T = [(⊤ ⊑ B₁, u), (B₁ ⊓ A₀ ⊑ C, v), (A₀ ⊓ C ⊑ B₀, w)]`, left-absorption yields
`T ⊨_LA (A₀ ⊑ B₀, uvw)` via `k * (u * k * v) * w = k * u * v * w`, even though `C` only carries
the `.mid`-tagged monomial `u * k * v` (necessitating the 4-tag automaton `elhrWTALA`). -/
theorem noncomm_prefix_absorption_example :
    let T : NormTBox :=
      [ (.subConcept none 1, some 0),
        (.andSub (some 1) (some 0) 2, some 1),
        (.andSub (some 0) (some 2) 3, some 2) ]
    NormEntailsLA T (.gci (.name 0) (.name 3))
      (LeftAbsorbMonomial.var 0 * LeftAbsorbMonomial.var 1 * LeftAbsorbMonomial.var 2) := by
  intro T
  rw [normEntailsLA_iff, entailsLA_iff]
  intro I hI
  rw [I.models_iff] at hI
  have h1 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, T, List.mem_cons]; left; rfl))
  have h2 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, T, List.mem_cons]; right; left; rfl))
  have h3 := (I.satisfies_gci_iff _ _ _).mp (hI _ (by
    simp only [NormTBox.toTBox_cons, T, List.mem_cons]; right; right; left; rfl))
  rw [I.satisfies_gci_iff]
  intro d k hk
  have hB1 : I.evalConcept (.name 1) d (I.interpMon (LeftAbsorbMonomial.var 0)) := by
    have := (I.evalRhs_name _ _ _).mp (h1 d 1 ((I.evalConcept_top _ _).mpr rfl))
    simpa using (I.evalConcept_name _ _ _).mpr this
  have hAnd1 : I.evalConcept (.and (.name 1) (.name 0)) d
      (I.interpMon (LeftAbsorbMonomial.var 0 * k)) :=
    (I.evalConcept_and_iff _ _ _ _).mpr ⟨_, _, rfl, hB1, hk⟩
  have hC : I.evalConcept (.name 2) d
      (I.interpMon (LeftAbsorbMonomial.var 0 * k * LeftAbsorbMonomial.var 1)) := by
    have := (I.evalRhs_name _ _ _).mp (h2 d _ hAnd1)
    simpa using (I.evalConcept_name _ _ _).mpr this
  have hAnd2 : I.evalConcept (.and (.name 0) (.name 2)) d
      (I.interpMon (k * (LeftAbsorbMonomial.var 0 * k * LeftAbsorbMonomial.var 1))) :=
    (I.evalConcept_and_iff _ _ _ _).mpr ⟨_, _, rfl, hk, hC⟩
  have hB0 := h3 d _ hAnd2
  have habs : k * (LeftAbsorbMonomial.var 0 * k * LeftAbsorbMonomial.var 1) =
      k * LeftAbsorbMonomial.var 0 * LeftAbsorbMonomial.var 1 := by
    simpa [mul_one] using LeftAbsorbMonomial.absorb_middle k 1
      (LeftAbsorbMonomial.var 0) (LeftAbsorbMonomial.var 1)
  rw [habs] at hB0
  simpa [mul_assoc] using hB0

end Papers.arxiv_2108_12774

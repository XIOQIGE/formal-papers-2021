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

public import Papers.arxiv_2105_07531.PropositionalSystems
public import Papers.arxiv_2105_07531.PropositionalSimulations
public import Papers.arxiv_2105_07531.FirstOrderLanguage
public import Papers.arxiv_2105_07531.FirstOrderLanguageAPI
public import Papers.arxiv_2105_07531.InductiveFormulaClass
public import Papers.arxiv_2105_07531.FirstOrderSemantics
public import Papers.arxiv_2105_07531.FirstOrderTheories
public import Papers.arxiv_2105_07531.TermTranslation
public import Papers.arxiv_2105_07531.PropositionalTranslation
public import Papers.arxiv_2105_07531.TwoSortedSequent
public import Papers.arxiv_2105_07531.SequentCalculus
public import Papers.arxiv_2105_07531.SequentPrincipalReduction
public import Papers.arxiv_2105_07531.FreeCutElimination
public import Papers.arxiv_2105_07531.SubformulaCalculus
public import Papers.arxiv_2105_07531.AlgebraicProofInterface
public import Papers.arxiv_2105_07531.OpenRingDegree
public import Papers.arxiv_2105_07531.LagrangeInterpolation
public import Papers.arxiv_2105_07531.FirstOrderDeduction
public import Papers.arxiv_2105_07531.SequentTranslation
public import Papers.arxiv_2105_07531.TranslationCounterexamples
public import Papers.arxiv_2105_07531.BigSumProperties
public import Papers.arxiv_2105_07531.BijectivePigeonhole
public import Papers.arxiv_2105_07531.GraphPigeonholeDefs
public import Papers.arxiv_2105_07531.GraphPigeonholePigeons
public import Papers.arxiv_2105_07531.GraphBijectivePigeonholePC
public import Papers.arxiv_2105_07531.GraphBijectivePigeonhole
public import Papers.arxiv_2105_07531.PigeonholeExamples
public import Papers.arxiv_2105_07531.PolynomialEvaluation
public import Papers.arxiv_2105_07531.PolynomialEvaluationLemmas
public import Papers.arxiv_2105_07531.AtomicSumEvaluation
public import Papers.arxiv_2105_07531.ProofLineEncoding
public import Papers.arxiv_2105_07531.FormalSoundness
public import Papers.arxiv_2105_07531.TermEvaluation
public import Papers.arxiv_2105_07531.FormulaEvaluation
public import Papers.arxiv_2105_07531.TranslationEquivalence
public import Papers.arxiv_2105_07531.OrderedLanguage
public import Papers.arxiv_2105_07531.OrderedTheory
public import Papers.arxiv_2105_07531.ClauseEncoding
public import Papers.arxiv_2105_07531.ResolventClauseLemmas
public import Papers.arxiv_2105_07531.ResolutionSimulation
public import Papers.arxiv_2105_07531.InequalityTheories

/-!
# First-Order Reasoning and Efficient Semi-Algebraic Proofs (`arXiv:2105.07531`)

Root umbrella module for the Lean 4 (`v4.36.0`) formalization of *First-Order Reasoning and
Efficient Semi-Algebraic Proofs* by Fedor Part, Neil Thapen, and Iddo Tzameret (`arXiv:2105.07531`,
DOI: https://doi.org/10.1016/j.apal.2024.103496), verified under standard Lean axioms.

## Main definitions

* Propositional and semi-algebraic proof systems (`PCRProof`, `PCRadProof`, `PCPlusProof`,
  `NullstellensatzDeriv`, `SoSDeriv`, `SoSBoolRefutable`) in
  `Papers.arxiv_2105_07531.PropositionalSystems`.
* Two-sorted first-order languages $\mathcal{L}_=^{\mathcal{R}}$ and $\mathcal{L}_\ge$, inductive
  formula hierarchies $\Phi_=^{\mathcal{R}}$ and $\Phi_\ge$, and theories
  $\mathsf{TPC}_{\mathcal{R}}$,
  $\mathsf{TSoS}$, and $\mathsf{TSoS}_\ge$ in `FirstOrderLanguage`, `FirstOrderTheories`,
  `OrderedLanguage`, and `OrderedTheory`.
* Propositional translations $\langle t \rangle_\alpha$ and $\langle \varphi \rangle_\alpha$,
  two-sorted sequent calculi $\mathsf{LK}_{\mathcal{R}}$ and $\mathsf{LK}_{\mathsf{SoS}}$, and
  first-order polynomial evaluation terms $\mathrm{eval}_d(f)$ in `PropositionalTranslation`,
  `SequentCalculus`, and `PolynomialEvaluation`.

## Main results

* `Papers.arxiv_2105_07531.pcrad_implicationally_complete`,
  `Papers.arxiv_2105_07531.pcPlus_real_implicationally_complete`: Propositions
  `the:alg_closed_complete` and `pro:pcP_complete`.
* `Papers.arxiv_2105_07531.pcr_bool_simEquiv_pcrad_bool_of_ringChar_pos`,
  `Papers.arxiv_2105_07531.pcr_degree_lower_bound_of_charZero`,
  `Papers.arxiv_2105_07531.sosBool_simEquiv_pcPlus_bool`: Propositions `pro:pcas_positive_char`
  and `prop:radLB`, and Theorem `thm:pcPSoSsim`.
* `Papers.arxiv_2105_07531.bPHP_refute_tpc`,
  `Papers.arxiv_2105_07531.cor_graph_bPHP_pcr`, `Papers.arxiv_2105_07531.cor_graph_bPHP_pcrad`,
  `Papers.arxiv_2105_07531.fPHP_refute_tsos`, `Papers.arxiv_2105_07531.cor_graph_fPHP_sosBool`:
  Section 4 pigeonhole refutations and constant-degree propositional corollaries.
* `Papers.arxiv_2105_07531.transLKR_field_infinite`,
  `Papers.arxiv_2105_07531.transTPC_field_infinite`,
  `Papers.arxiv_2105_07531.the_prop_soundness_PCrad`,
  `Papers.arxiv_2105_07531.the_PCrad_completeness`,
  `Papers.arxiv_2105_07531.the_SoS_translation`: Sections 6--8 forward translations, propositional
  soundness, and bidirectional translation equivalences.
* `Papers.arxiv_2105_07531.pro_simulate_resolution`,
  `Papers.arxiv_2105_07531.not_tsos_refutes_all_resolution`: Section 9 simulation of Resolution in
  $\mathsf{TSoS}_\ge$ and separation from $\mathsf{TSoS}$.

## References

* Fedor Part, Neil Thapen, and Iddo Tzameret, *First-Order Reasoning and Efficient Semi-Algebraic
  Proofs*, Annals of Pure and Applied Logic 176 (2025), 103496 (`arXiv:2105.07531`).
-/

public section

namespace Papers.arxiv_2105_07531

/-! ### Joint Non-Vacuity Witnesses on Intended-Domain Objects -/

/-- Explicit degree-$2$ bipartite graph family $G_n$ with $n + 1$ pigeons and $n$ holes (`i`
connected to `min i (n - 1)` when $n \ge 1$), witnessing the hypotheses of Section 4's graph
pigeonhole corollaries for all $n \in \mathbb{N}$. -/
def pathBipartiteGraphFamily : BoundedBipartiteGraphFamily 2 where
  numPigeons n := n + 1
  adj n i j := decide (i < n + 1 ∧ j < n ∧ (j = i ∨ i = j + 1))
  holeNbr k n i :=
    if n = 0 then 0
    else if k.val = 0 then min i (n - 1)
    else i - 1
  pigeonNbr k _ j := if k.val = 0 then j else j + 1
  adj_bounds _ _ _ h := by
    have ⟨hi, hj, _⟩ := of_decide_eq_true h
    exact ⟨hi, hj⟩
  mem_holeNbr_of_adj n i j h := by
    have ⟨hi, hj, hor⟩ := of_decide_eq_true h
    have hn0 : n ≠ 0 := by omega
    rcases hor with rfl | rfl
    · refine ⟨⟨0, by decide⟩, ?_⟩
      simp [hn0, Nat.min_eq_left (Nat.le_sub_one_of_lt hj)]
    · refine ⟨⟨1, by decide⟩, ?_⟩
      simp [hn0]
  mem_pigeonNbr_of_adj _ i j h := by
    have ⟨_, _, hor⟩ := of_decide_eq_true h
    rcases hor with rfl | rfl
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩

/-- Joint non-vacuity witness for bounded-degree graph `bPHP` and `fPHP` refutations over `ℚ` and
`ℝ`: `pathBipartiteGraphFamily` has strictly more pigeons than holes for every `n : ℕ` and yields
both universal first-order refutations and uniform constant-degree `PCRad ℚ` and `SoS + Bool`
refutations. -/
theorem nonvacuity_graph_php_families :
    TPCProvable ℚ (.mkForallInd 0 ((bPHPGraph ℚ pathBipartiteGraphFamily (.fvar 0)).not)) ∧
      (∃ d₁ : ℕ, ∀ (α : Assignment ℚ) (n : ℕ),
        PCRadRefutable
          (transFormula (α.updateInd 0 n) (bPHPGraph ℚ pathBipartiteGraphFamily (.fvar 0))) d₁) ∧
      TSoSProvable (.mkForallInd 0 ((fPHPGraph pathBipartiteGraphFamily (.fvar 0)).not)) ∧
      (∃ d₂ : ℕ, ∀ (α : Assignment ℝ) (n : ℕ),
        SoSBoolRefutable
          (transFormula (α.updateInd 0 n) (fPHPGraph pathBipartiteGraphFamily (.fvar 0))) d₂) := by
  have hne : ∀ n : ℕ, (pathBipartiteGraphFamily.numPigeons n : ℚ) ≠ (n : ℚ) :=
    fun n ↦ by exact_mod_cast Nat.succ_ne_self n
  have hlt : ∀ n : ℕ, n < pathBipartiteGraphFamily.numPigeons n := fun n ↦ Nat.lt_succ_self n
  exact ⟨cor_graph_bPHP_forall_tpc pathBipartiteGraphFamily hne,
    cor_graph_bPHP_pcrad pathBipartiteGraphFamily hne,
    cor_graph_fPHP_forall_tsos pathBipartiteGraphFamily hlt,
    cor_graph_fPHP_sosBool pathBipartiteGraphFamily hlt⟩

/-- Joint non-vacuity witness for Theorems `the:PCrad_completeness` and `the:SoS_translation` on a
non-pure-index formula mentioning the oracle `X`: `fPHPGraph pathBipartiteGraphFamily (.fvar 0)` is
locally closed, belongs to $\Phi_=^{\mathbb{R}}$, has no ring quantifiers or free ring variables,
and satisfies both sides of `the_SoS_translation`. -/
theorem nonvacuity_sos_translation_equivalence :
    let φ := fPHPGraph pathBipartiteGraphFamily (.fvar 0)
    φ.IsLC ∧ φ.IsIndPC ∧ φ.NoRingQuantifiers ∧ φ.freeRingVars = ∅ ∧ φ.freeIndVars ⊆ {0} ∧
      φ.isPureIndex = false ∧
      TSoSProvable (.mkForallInd 0 φ.not) ∧
      (∃ d : ℕ, ∀ n : ℕ,
        SoSBoolRefutable (transFormula ((Assignment.default ℝ).updateInd 0 n) φ) d) := by
  let φ := fPHPGraph pathBipartiteGraphFamily (.fvar 0)
  have hLC : φ.IsLC := fPHPGraph_isLC pathBipartiteGraphFamily (s_n := .fvar 0) trivial
  have hInd : φ.IsIndPC := fPHPGraph_isIndPC pathBipartiteGraphFamily (.fvar 0)
  have hprov : TSoSProvable (.mkForallInd 0 φ.not) :=
    cor_graph_fPHP_forall_tsos pathBipartiteGraphFamily fun n ↦ Nat.lt_succ_self n
  obtain ⟨d, hd⟩ :=
    cor_graph_fPHP_sosBool pathBipartiteGraphFamily fun n ↦ Nat.lt_succ_self n
  have hNRQ : φ.NoRingQuantifiers := fPHPGraph_noRingQuantifiers pathBipartiteGraphFamily (.fvar 0)
  refine ⟨hLC, hInd, hNRQ, rfl, by decide, rfl, hprov, ⟨d, fun n ↦ hd (Assignment.default ℝ) n⟩⟩

/-- Joint non-vacuity witness for Section 9's `pro_simulate_resolution_of_unsat` on an explicit
2-variable unsatisfiable CNF sequence `C(n) = [[x_n ∨ x_{n+1}], [x_n ∨ ¬x_{n+1}], [¬x_n ∨ x_{n+1}],
[¬x_n ∨ ¬x_{n+1}]]`. -/
theorem nonvacuity_resolution_simulation_tsosGe :
    ∃ C : ℕ → Cslib.Logic.PL.CNF ℕ,
      (∀ n, (C n).length = 4) ∧
      (∀ n, ¬ (C n).Satisfiable) ∧
      TSoSGeProvable (.mkForallInd 0 (embedFormula (cnfSatFormula C 0)).not) := by
  let C : ℕ → Cslib.Logic.PL.CNF ℕ := fun n ↦
    [[(n, true), (n + 1, true)],
     [(n, true), (n + 1, false)],
     [(n, false), (n + 1, true)],
     [(n, false), (n + 1, false)]]
  have hunsat : ∀ n : ℕ, ¬ (C n).Satisfiable := by
    rintro n ⟨σ, hσ⟩
    cases h0 : σ n <;> cases h1 : σ (n + 1) <;>
      simp [C, Cslib.Logic.PL.CNF.eval, Cslib.Logic.PL.Clause.eval, Cslib.Logic.PL.Literal.eval,
        h0, h1] at hσ
  exact ⟨C, fun _ ↦ rfl, hunsat, pro_simulate_resolution_of_unsat C 0 hunsat⟩

end Papers.arxiv_2105_07531

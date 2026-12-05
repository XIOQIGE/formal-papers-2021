module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Nuckchady, "SIS/R model on Bi-Uniform
   Hypergraph", arXiv:2112.15427 (v1), https://arxiv.org/abs/2112.15427. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15427.Defs
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Hypergraph SIS Model and Theorem 5

Exact continuous-time Markov chain description of the hypergraph SIS epidemic model, its
block tridiagonal Kolmogorov forward generator across infected-count classes `S^k`, and
Theorem 5 governing the derivatives of expected susceptible and infected node counts `[S]` and
`[I]`.

## Main declarations

* `Papers.arxiv_2112_15427.sisRate`,
  `Papers.arxiv_2112_15427.hasNonnegOffDiag_sisRate`: off-diagonal SIS transition rate
  kernel and nonnegativity.
* `Papers.arxiv_2112_15427.sisGenerator`,
  `Papers.arxiv_2112_15427.sisGenerator_isMarkovGenerator`,
  `Papers.arxiv_2112_15427.sisForwardMatrix`,
  `Papers.arxiv_2112_15427.sisForwardMatrix_diag`,
  `Papers.arxiv_2112_15427.sum_col_sisForwardMatrix_eq_zero`: conservative Markov jump
  generator and forward matrix `P = Qᵀ`.
* `Papers.arxiv_2112_15427.sisBlockA`,
  `Papers.arxiv_2112_15427.sisBlockB`,
  `Papers.arxiv_2112_15427.sisBlockC`,
  `Papers.arxiv_2112_15427.sisBlockA_eq_forward`,
  `Papers.arxiv_2112_15427.sisBlockB_eq_forward`,
  `Papers.arxiv_2112_15427.sisBlockC_eq_forward`,
  `Papers.arxiv_2112_15427.sisBlockB_diag`,
  `Papers.arxiv_2112_15427.sum_col_sisBlockA_succ`,
  `Papers.arxiv_2112_15427.sum_col_sisBlockC_pred`,
  `Papers.arxiv_2112_15427.sum_col_sisBlockA_add_B_add_C_eq_zero`,
  `Papers.arxiv_2112_15427.hasDerivAt_sisClass_vector`: block tridiagonal partition of `P`
  across `SISClass V k`.
* `Papers.arxiv_2112_15427.hasDerivAt_sisExpectedS_of_forwardODE`,
  `Papers.arxiv_2112_15427.hasDerivAt_sisExpectedI_of_forwardODE`,
  `Papers.arxiv_2112_15427.sisDist`,
  `Papers.arxiv_2112_15427.isProbDist_sisDist`,
  `Papers.arxiv_2112_15427.hasDerivAt_sisExpectedS_semigroup`,
  `Papers.arxiv_2112_15427.hasDerivAt_sisExpectedI_semigroup`,
  `Papers.arxiv_2112_15427.sisExpectedS_add_sisExpectedI_sisDist`: Theorem 5 for general
  forward-ODE solutions and for the Markov semigroup `p₀ ᵥ* exp (t • Q)`.
* `Papers.arxiv_2112_15427.fin3Hypergraph`,
  `Papers.arxiv_2112_15427.fin3InitDist`,
  `Papers.arxiv_2112_15427.fin3SISWitness`: concrete nontrivial positive witness on
  `Fin 3`.

## Source correspondence

* `Paperarxiv.tex:50-60`: `sisRate`, `sisRate_update_infected`, `sisRate_update_susceptible`,
  `sisRate_eq_zero_of_no_infected_neighbor`, `hasNonnegOffDiag_sisRate`.
* `Paperarxiv.tex:61-96`: `sisGenerator`, `sisGenerator_isMarkovGenerator`,
  `sisForwardMatrix`, `sisForwardMatrix_diag`, `sum_col_sisForwardMatrix_eq_zero`, `sisBlockA`,
  `sisBlockB`, `sisBlockC`, `sisBlockA_eq_forward`, `sisBlockB_eq_forward`,
  `sisBlockC_eq_forward`, `sisBlockB_diag`, `hasDerivAt_sisClass_vector`. Note that
  `sisBlockB_diag` repairs the missing `-τ` factor and `k + 1` index typo in
  `Paperarxiv.tex:95` to `-τ * sisTotalSI H f σ.1 - γ * k`.
* `Paperarxiv.tex:99-125` (Theorem 5): `sum_col_sisBlockA_succ`, `sum_col_sisBlockC_pred`,
  `sum_col_sisBlockA_add_B_add_C_eq_zero`, `sum_class_forward_sisExpectedS`,
  `sum_class_forward_sisExpectedI`, `hasDerivAt_sisExpectedS_of_forwardODE`,
  `hasDerivAt_sisExpectedI_of_forwardODE`, `sisDist`, `isProbDist_sisDist`,
  `hasDerivAt_sisExpectedS_semigroup`, `hasDerivAt_sisExpectedI_semigroup`,
  `sisExpectedS_add_sisExpectedI_sisDist`.

## Formalization Notes

None; see `Papers/arxiv_2112_15427/Errata.lean`.
-/

namespace Papers.arxiv_2112_15427

open Hypergraph
open scoped BigOperators Matrix

public section

/-! ### 1. Single-vertex transition flips and cardinality helpers -/

section SingleVertexFlips

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem filter_update_infected {σ : V → SISState} {v : V} (hv : σ v = .S) :
    Finset.univ.filter (fun u ↦ Function.update σ v .I u = .I) =
      insert v (Finset.univ.filter (fun u ↦ σ u = .I)) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases huv : u = v
  · subst huv; simp [hv]
  · simp [huv]

private theorem filter_update_susceptible {σ : V → SISState} {v : V} (hv : σ v = .I) :
    Finset.univ.filter (fun u ↦ Function.update σ v .S u = .I) =
      (Finset.univ.filter (fun u ↦ σ u = .I)).erase v := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases huv : u = v
  · subst huv; simp [hv]
  · simp [huv]

/-- Infecting a single susceptible vertex `v` increases the infected count by `1`. -/
theorem sisInfectedCount_update_infected {σ : V → SISState} {v : V} (hv : σ v = .S) :
    sisInfectedCount (Function.update σ v .I) = sisInfectedCount σ + 1 := by
  rw [sisInfectedCount_def, sisInfectedCount_def, filter_update_infected hv,
    Finset.card_insert_of_notMem]
  simp [hv]

/-- Infecting a single susceptible vertex `v` decreases the susceptible count by `1`. -/
theorem sisSusceptibleCount_update_infected {σ : V → SISState} {v : V} (hv : σ v = .S) :
    sisSusceptibleCount (Function.update σ v .I) + 1 = sisSusceptibleCount σ := by
  have h1 := sisSusceptibleCount_add_sisInfectedCount (Function.update σ v .I)
  have h2 := sisSusceptibleCount_add_sisInfectedCount σ
  rw [sisInfectedCount_update_infected hv] at h1
  omega

/-- Recovering a single infected vertex `v` decreases the infected count by `1`. -/
theorem sisInfectedCount_update_susceptible {σ : V → SISState} {v : V} (hv : σ v = .I) :
    sisInfectedCount (Function.update σ v .S) + 1 = sisInfectedCount σ := by
  rw [sisInfectedCount_def, sisInfectedCount_def, filter_update_susceptible hv]
  exact Finset.card_erase_add_one (by simp [hv])

/-- Recovering a single infected vertex `v` increases the susceptible count by `1`. -/
theorem sisSusceptibleCount_update_susceptible {σ : V → SISState} {v : V} (hv : σ v = .I) :
    sisSusceptibleCount (Function.update σ v .S) = sisSusceptibleCount σ + 1 := by
  have h1 := sisSusceptibleCount_add_sisInfectedCount (Function.update σ v .S)
  have h2 := sisSusceptibleCount_add_sisInfectedCount σ
  have h3 := sisInfectedCount_update_susceptible hv
  omega

/-- Integer-cast version of `sisInfectedCount_update_infected`. -/
theorem sisInfectedCount_update_infected_int {σ : V → SISState} {v : V} (hv : σ v = .S) :
    (sisInfectedCount (Function.update σ v .I) : ℤ) = (sisInfectedCount σ : ℤ) + 1 := by
  exact_mod_cast sisInfectedCount_update_infected hv

/-- Integer-cast version of `sisInfectedCount_update_susceptible`. -/
theorem sisInfectedCount_update_susceptible_int {σ : V → SISState} {v : V} (hv : σ v = .I) :
    (sisInfectedCount (Function.update σ v .S) : ℤ) = (sisInfectedCount σ : ℤ) - 1 := by
  have h := sisInfectedCount_update_susceptible hv
  omega

omit [Fintype V] in
private theorem update_infected_ne_self {σ : V → SISState} {v : V} (hv : σ v = .S) :
    Function.update σ v .I ≠ σ := by
  intro h
  have := congr_fun h v
  simp [hv] at this

omit [Fintype V] in
private theorem update_susceptible_ne_self {σ : V → SISState} {v : V} (hv : σ v = .I) :
    Function.update σ v .S ≠ σ := by
  intro h
  have := congr_fun h v
  simp [hv] at this

omit [Fintype V] in
private theorem eq_of_update_infected_eq {σ : V → SISState} {v w : V}
    (hv : σ v = .S) (_hw : σ w = .S)
    (heq : Function.update σ v .I = Function.update σ w .I) : v = w := by
  by_contra hne
  have := congr_fun heq v
  simp [Function.update_of_ne hne, hv] at this

omit [Fintype V] in
private theorem eq_of_update_susceptible_eq {σ : V → SISState} {v w : V}
    (hv : σ v = .I) (_hw : σ w = .I)
    (heq : Function.update σ v .S = Function.update σ w .S) : v = w := by
  by_contra hne
  have := congr_fun heq v
  simp [Function.update_of_ne hne, hv] at this

omit [Fintype V] in
private theorem ne_update_susceptible_of_update_infected {σ : V → SISState} {v w : V}
    (hv : σ v = .S) (_hw : σ w = .I) :
    Function.update σ v .I ≠ Function.update σ w .S := by
  intro heq
  have hval := congr_fun heq v
  by_cases hvw : v = w
  · subst hvw; simp at hval
  · simp [Function.update_of_ne hvw, hv] at hval

end SingleVertexFlips

/-! ### 2. Off-diagonal SIS transition rate kernel -/

section RateKernel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Off-diagonal transition rate kernel `sisRate` from configuration `σ` to `σ'`:
infection rate `sisNodeInfectionRate H f τ σ v` when a single susceptible node `v` becomes
infected, recovery rate `γ` when a single infected node becomes susceptible, and `0`
otherwise. -/
noncomputable def sisRate (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (σ σ' : V → SISState) : ℝ :=
  (∑ v : V, if σ v = .S ∧ ∀ u : V, σ' u = Function.update σ v .I u then
    sisNodeInfectionRate H f τ σ v else 0) +
    ∑ v : V, if σ v = .I ∧ ∀ u : V, σ' u = Function.update σ v .S u then γ else 0

/-- Definitional expansion of `sisRate`. -/
theorem sisRate_def (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (σ σ' : V → SISState) :
    sisRate H f τ γ σ σ' =
      (∑ v : V, if σ v = .S ∧ ∀ u : V, σ' u = Function.update σ v .I u then
        sisNodeInfectionRate H f τ σ v else 0) +
        ∑ v : V, if σ v = .I ∧ ∀ u : V, σ' u = Function.update σ v .S u then γ else 0 := (rfl)

/-- Evaluating `sisRate` on a single-vertex infection transition `σ ↦ Function.update σ v .I`. -/
@[simp]
theorem sisRate_update_infected (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    {σ : V → SISState} {v : V} (hv : σ v = .S) :
    sisRate H f τ γ σ (Function.update σ v .I) = sisNodeInfectionRate H f τ σ v := by
  rw [sisRate_def]
  have h1 : (∑ w : V, if σ w = .S ∧ ∀ u : V, Function.update σ v .I u =
      Function.update σ w .I u then sisNodeInfectionRate H f τ σ w else 0) =
      sisNodeInfectionRate H f τ σ v := by
    rw [Finset.sum_eq_single v]
    · simp [hv]
    · intro w _ hne
      rw [ite_eq_right_iff]
      rintro ⟨hw, hfun⟩
      exact (hne (eq_of_update_infected_eq hw hv (funext hfun).symm)).elim
    · simp
  have h2 : (∑ w : V, if σ w = .I ∧ ∀ u : V, Function.update σ v .I u =
      Function.update σ w .S u then γ else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro ⟨hw, hfun⟩
    exact (ne_update_susceptible_of_update_infected hv hw (funext hfun)).elim
  rw [h1, h2, add_zero]

/-- Evaluating `sisRate` on a single-vertex recovery transition `σ ↦ Function.update σ v .S`. -/
@[simp]
theorem sisRate_update_susceptible (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    {σ : V → SISState} {v : V} (hv : σ v = .I) :
    sisRate H f τ γ σ (Function.update σ v .S) = γ := by
  rw [sisRate_def]
  have h1 : (∑ w : V, if σ w = .S ∧ ∀ u : V, Function.update σ v .S u =
      Function.update σ w .I u then sisNodeInfectionRate H f τ σ w else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro ⟨hw, hfun⟩
    exact (ne_update_susceptible_of_update_infected hw hv (funext hfun).symm).elim
  have h2 : (∑ w : V, if σ w = .I ∧ ∀ u : V, Function.update σ v .S u =
      Function.update σ w .S u then γ else 0) = γ := by
    rw [Finset.sum_eq_single v]
    · simp [hv]
    · intro w _ hne
      rw [ite_eq_right_iff]
      rintro ⟨hw, hfun⟩
      exact (hne (eq_of_update_susceptible_eq hw hv (funext hfun).symm)).elim
    · simp
  rw [h1, h2, zero_add]

/-- Any transition that is neither a single-vertex infection nor a single-vertex recovery has
rate zero. -/
theorem sisRate_eq_zero (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) {σ σ' : V → SISState}
    (hinf : ¬ ∃ v : V, σ v = .S ∧ σ' = Function.update σ v .I)
    (hrec : ¬ ∃ v : V, σ v = .I ∧ σ' = Function.update σ v .S) :
    sisRate H f τ γ σ σ' = 0 := by
  rw [sisRate_def]
  have h1 : (∑ v : V, if σ v = .S ∧ ∀ u : V, σ' u = Function.update σ v .I u then
      sisNodeInfectionRate H f τ σ v else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro ⟨hv, hfun⟩
    exact (hinf ⟨v, hv, funext hfun⟩).elim
  have h2 : (∑ v : V, if σ v = .I ∧ ∀ u : V, σ' u = Function.update σ v .S u then γ else 0) =
      0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro ⟨hv, hfun⟩
    exact (hrec ⟨v, hv, funext hfun⟩).elim
  rw [h1, h2, add_zero]

/-- Diagonal entries of `sisRate` vanish identically. -/
@[simp]
theorem sisRate_self (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (σ : V → SISState) :
    sisRate H f τ γ σ σ = 0 :=
  sisRate_eq_zero H f τ γ
    (fun ⟨_, hv, h⟩ ↦ update_infected_ne_self hv h.symm)
    (fun ⟨_, hv, h⟩ ↦ update_susceptible_ne_self hv h.symm)

/-- When `f 0 = 0`, a susceptible vertex `v` with no infected neighbor sharing an incident
hyperedge has zero infection rate, and hence zero single-vertex infection transition rate. -/
theorem sisRate_eq_zero_of_no_infected_neighbor (H : Hypergraph V) {f : ℤ → ℝ} (hf0 : f 0 = 0)
    (τ γ : ℝ) {σ : V → SISState} {v : V} (hv : σ v = .S)
    (hno : ¬ ∃ q : V, q ≠ v ∧ σ q = .I ∧ ∃ h ∈ E(H), v ∈ h ∧ q ∈ h) :
    sisRate H f τ γ σ (Function.update σ v .I) = 0 := by
  rw [sisRate_update_infected H f τ γ hv, sisNodeInfectionRate_def]
  have hzero : ∀ h ∈ incEdgeFinset H v, f (sisInfectedInEdge σ h : ℤ) = 0 := by
    intro h hh
    rw [mem_incEdgeFinset] at hh
    have hempty : {q : V | q ∈ h ∧ σ q = .I} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hqh hqI
      by_cases hqv : q = v
      · subst hqv; rw [hv] at hqI; cases hqI
      · exact hno ⟨q, hqv, hqI, h, hh.1, hh.2, hqh⟩
    rw [sisInfectedInEdge_def, hempty, Set.ncard_empty, Nat.cast_zero, hf0]
  rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Pointwise nonnegativity of `sisRate` when `0 ≤ τ`, `0 ≤ γ`, and `f` is nonnegative on `ℕ`. -/
theorem sisRate_nonneg (H : Hypergraph V) {f : ℤ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f (n : ℤ))
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (σ σ' : V → SISState) :
    0 ≤ sisRate H f τ γ σ σ' := by
  rw [sisRate_def]
  refine add_nonneg (Finset.sum_nonneg fun v _ ↦ ?_) (Finset.sum_nonneg fun v _ ↦ ?_)
  · split_ifs
    · rw [sisNodeInfectionRate_def]
      exact mul_nonneg hτ (Finset.sum_nonneg fun h _ ↦ hf _)
    · exact le_rfl
  · split_ifs <;> linarith

/-- The SIS transition kernel `sisRate` has nonnegative off-diagonal entries when `0 ≤ τ`,
`0 ≤ γ`, and `f` is nonnegative on `ℕ`. -/
theorem hasNonnegOffDiag_sisRate (H : Hypergraph V) {f : ℤ → ℝ}
    (hf : ∀ n : ℕ, 0 ≤ f (n : ℤ)) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) :
    ProbabilityTheory.HasNonnegOffDiag (sisRate H f τ γ) :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg (sisRate_nonneg H hf hτ hγ)

/-- Outgoing transition rate sum from configuration `σ` equals `τ * N_{SI}(σ) + γ * N_I(σ)`. -/
theorem sum_sisRate_eq (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (σ : V → SISState) :
    ∑ σ' : V → SISState, sisRate H f τ γ σ σ' =
      τ * sisTotalSI H f σ + γ * (sisInfectedCount σ : ℝ) := by
  simp only [sisRate_def, Finset.sum_add_distrib]
  have hinf : (∑ σ' : V → SISState, ∑ v : V,
      if σ v = .S ∧ ∀ u : V, σ' u = Function.update σ v .I u then
        sisNodeInfectionRate H f τ σ v else 0) = τ * sisTotalSI H f σ := by
    rw [Finset.sum_comm, mul_sisTotalSI_eq_sum_nodeRate]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : σ v = .S
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hv).elim),
        Finset.sum_eq_single (Function.update σ v .I)]
      · simp [hv]
      · intro σ' _ hne
        rw [ite_eq_right_iff]
        rintro ⟨_, hfun⟩
        exact (hne (funext hfun)).elim
      · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)]
      refine Finset.sum_eq_zero fun σ' _ ↦ ?_
      rw [ite_eq_right_iff]
      rintro ⟨h, _⟩
      exact (hv h).elim
  have hrec : (∑ σ' : V → SISState, ∑ v : V,
      if σ v = .I ∧ ∀ u : V, σ' u = Function.update σ v .S u then γ else 0) =
      γ * (sisInfectedCount σ : ℝ) := by
    rw [Finset.sum_comm]
    have hsum : (∑ v : V, ∑ σ' : V → SISState,
        if σ v = .I ∧ ∀ u : V, σ' u = Function.update σ v .S u then γ else 0) =
        ∑ v : V, if σ v = .I then γ else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : σ v = .I
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hv).elim),
          Finset.sum_eq_single (Function.update σ v .S)]
        · simp [hv]
        · intro σ' _ hne
          rw [ite_eq_right_iff]
          rintro ⟨_, hfun⟩
          exact (hne (funext hfun)).elim
        · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)]
        refine Finset.sum_eq_zero fun σ' _ ↦ ?_
        rw [ite_eq_right_iff]
        rintro ⟨h, _⟩
        exact (hv h).elim
    rw [hsum]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      sisInfectedCount_def, mul_comm]
  rw [hinf, hrec]

end RateKernel

/-! ### 3. Conservative Markov generator and forward transition matrix -/

section GeneratorAndForward

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Conservative continuous-time Markov generator `Q` of the hypergraph SIS model. -/
noncomputable def sisGenerator (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) :
    Matrix (V → SISState) (V → SISState) ℝ :=
  ProbabilityTheory.jumpRateMatrix (sisRate H f τ γ)

/-- Definitional expansion of `sisGenerator`. -/
theorem sisGenerator_def (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) :
    sisGenerator H f τ γ = ProbabilityTheory.jumpRateMatrix (sisRate H f τ γ) := (rfl)

/-- Off-diagonal entries of `sisGenerator` agree with `sisRate`. -/
theorem sisGenerator_of_ne (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    {σ σ' : V → SISState} (h : σ ≠ σ') :
    sisGenerator H f τ γ σ σ' = sisRate H f τ γ σ σ' :=
  ProbabilityTheory.jumpRateMatrix_of_ne (sisRate H f τ γ) h

/-- Diagonal entries of `sisGenerator` equal `-τ * N_{SI}(σ) - γ * N_I(σ)`. -/
theorem sisGenerator_diag (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (σ : V → SISState) :
    sisGenerator H f τ γ σ σ = -τ * sisTotalSI H f σ - γ * (sisInfectedCount σ : ℝ) := by
  classical
  rw [sisGenerator_def, ProbabilityTheory.jumpRateMatrix_diag]
  have hsum : ∑ σ' ∈ Finset.univ.erase σ, sisRate H f τ γ σ σ' =
      ∑ σ' : V → SISState, sisRate H f τ γ σ σ' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ), sisRate_self, zero_add]
  rw [hsum, sum_sisRate_eq]
  ring

/-- Every row of `sisGenerator` sums to zero. -/
theorem sum_row_sisGenerator_eq_zero (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (σ : V → SISState) :
    ∑ σ' : V → SISState, sisGenerator H f τ γ σ σ' = 0 :=
  ProbabilityTheory.sum_jumpRateMatrix_row (sisRate H f τ γ) σ

/-- Under `0 ≤ τ`, `0 ≤ γ`, and `0 ≤ f n` for `n : ℕ`, `sisGenerator` is a conservative Markov
generator. -/
theorem sisGenerator_isMarkovGenerator (H : Hypergraph V) {f : ℤ → ℝ}
    (hf : ∀ n : ℕ, 0 ≤ f (n : ℤ)) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) :
    (sisGenerator H f τ γ).IsMarkovGenerator := by
  rw [sisGenerator_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff]
  exact hasNonnegOffDiag_sisRate H hf hτ hγ

/-- Forward Kolmogorov transition matrix `P = Qᵀ` of the hypergraph SIS model. -/
noncomputable def sisForwardMatrix (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) :
    Matrix (V → SISState) (V → SISState) ℝ :=
  (sisGenerator H f τ γ)ᵀ

/-- Definitional expansion of `sisForwardMatrix`. -/
theorem sisForwardMatrix_def (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) :
    sisForwardMatrix H f τ γ = (sisGenerator H f τ γ)ᵀ := (rfl)

/-- Entrywise evaluation of `sisForwardMatrix`. -/
@[simp]
theorem sisForwardMatrix_apply (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (σ σ' : V → SISState) :
    sisForwardMatrix H f τ γ σ σ' = sisGenerator H f τ γ σ' σ := (rfl)

/-- Off-diagonal entries `P σ σ'` equal the transition rate from `σ'` to `σ`. -/
theorem sisForwardMatrix_of_ne (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    {σ σ' : V → SISState} (h : σ ≠ σ') :
    sisForwardMatrix H f τ γ σ σ' = sisRate H f τ γ σ' σ := by
  rw [sisForwardMatrix_apply, sisGenerator_of_ne H f τ γ h.symm]

/-- Diagonal entries of `sisForwardMatrix` equal `-τ * N_{SI}(σ) - γ * N_I(σ)`. -/
theorem sisForwardMatrix_diag (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (σ : V → SISState) :
    sisForwardMatrix H f τ γ σ σ = -τ * sisTotalSI H f σ - γ * (sisInfectedCount σ : ℝ) := by
  rw [sisForwardMatrix_apply, sisGenerator_diag]

/-- Every column of `sisForwardMatrix` sums to zero. -/
theorem sum_col_sisForwardMatrix_eq_zero (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (σ : V → SISState) :
    ∑ σ' : V → SISState, sisForwardMatrix H f τ γ σ' σ = 0 := by
  simpa [sisForwardMatrix_apply] using sum_row_sisGenerator_eq_zero H f τ γ σ

end GeneratorAndForward

/-! ### 4. Partition block matrices `A^k`, `B^k`, `C^k` and block tridiagonal ODE -/

section PartitionBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Infection block `A^k` mapping probabilities on `S^(k - 1)` to `S^k`. -/
noncomputable def sisBlockA (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ) :
    Matrix (SISClass V k) (SISClass V (k - 1)) ℝ :=
  fun σᵢ σⱼ ↦ ∑ v : V, if σⱼ.1 v = .S ∧ ∀ u : V, σᵢ.1 u = Function.update σⱼ.1 v .I u then
    sisNodeInfectionRate H f τ σⱼ.1 v else 0

/-- Definitional expansion of `sisBlockA`. -/
theorem sisBlockA_def (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ)
    (σᵢ : SISClass V k) (σⱼ : SISClass V (k - 1)) :
    sisBlockA H f τ k σᵢ σⱼ =
      ∑ v : V, if σⱼ.1 v = .S ∧ ∀ u : V, σᵢ.1 u = Function.update σⱼ.1 v .I u then
        sisNodeInfectionRate H f τ σⱼ.1 v else 0 := (rfl)

/-- Evaluating `sisBlockA` on a single-vertex infection flip `σⱼ ↦ Function.update σⱼ.1 v .I`. -/
theorem sisBlockA_update_infected (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ)
    {σᵢ : SISClass V k} {σⱼ : SISClass V (k - 1)} {v : V} (hv : σⱼ.1 v = .S)
    (heq : σᵢ.1 = Function.update σⱼ.1 v .I) :
    sisBlockA H f τ k σᵢ σⱼ = sisNodeInfectionRate H f τ σⱼ.1 v := by
  rw [sisBlockA_def, Finset.sum_eq_single v]
  · simp [hv, heq]
  · intro w _ hne
    rw [ite_eq_right_iff]
    rintro ⟨hw, hfun⟩
    exact (hne (eq_of_update_infected_eq hw hv (heq.symm.trans (funext hfun)).symm)).elim
  · simp

/-- Entries of `sisBlockA` vanish when `σᵢ` does not arise from `σⱼ` by a single infection. -/
theorem sisBlockA_eq_zero (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ)
    {σᵢ : SISClass V k} {σⱼ : SISClass V (k - 1)}
    (hno : ¬ ∃ v : V, σⱼ.1 v = .S ∧ σᵢ.1 = Function.update σⱼ.1 v .I) :
    sisBlockA H f τ k σᵢ σⱼ = 0 := by
  rw [sisBlockA_def]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [ite_eq_right_iff]
  rintro ⟨hv, hfun⟩
  exact (hno ⟨v, hv, funext hfun⟩).elim

omit [DecidableEq V] in
/-- Diagonal staying block `B^k` on `S^k`, with diagonal `-τ * N_{SI}(σ) - γ * k`. -/
noncomputable def sisBlockB (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (k : ℤ) :
    Matrix (SISClass V k) (SISClass V k) ℝ :=
  fun σᵢ σⱼ ↦ if σᵢ = σⱼ then -τ * sisTotalSI H f σᵢ.1 - γ * (k : ℝ) else 0

omit [DecidableEq V] in
/-- Definitional expansion of `sisBlockB`. -/
theorem sisBlockB_def (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (k : ℤ)
    (σᵢ σⱼ : SISClass V k) :
    sisBlockB H f τ γ k σᵢ σⱼ =
      if σᵢ = σⱼ then -τ * sisTotalSI H f σᵢ.1 - γ * (k : ℝ) else 0 := (rfl)

omit [DecidableEq V] in
/-- Diagonal entry formula for `sisBlockB`: `-τ * N_{SI}(σ) - γ * k`. -/
@[simp]
theorem sisBlockB_diag (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (k : ℤ)
    (σ : SISClass V k) :
    sisBlockB H f τ γ k σ σ = -τ * sisTotalSI H f σ.1 - γ * (k : ℝ) := by
  rw [sisBlockB_def, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

omit [DecidableEq V] in
/-- Off-diagonal entries of `sisBlockB` vanish identically. -/
theorem sisBlockB_of_ne (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (k : ℤ)
    {σᵢ σⱼ : SISClass V k} (h : σᵢ ≠ σⱼ) :
    sisBlockB H f τ γ k σᵢ σⱼ = 0 := by
  rw [sisBlockB_def, ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim)]

/-- Recovery block `C^k` mapping probabilities on `S^(k + 1)` to `S^k`. -/
def sisBlockC (γ : ℝ) (k : ℤ) :
    Matrix (SISClass V k) (SISClass V (k + 1)) ℝ :=
  fun σᵢ σⱼ ↦ ∑ v : V, if σⱼ.1 v = .I ∧ ∀ u : V, σᵢ.1 u = Function.update σⱼ.1 v .S u then
    γ else 0

/-- Definitional expansion of `sisBlockC`. -/
theorem sisBlockC_def (γ : ℝ) (k : ℤ) (σᵢ : SISClass V k) (σⱼ : SISClass V (k + 1)) :
    sisBlockC γ k σᵢ σⱼ =
      ∑ v : V, if σⱼ.1 v = .I ∧ ∀ u : V, σᵢ.1 u = Function.update σⱼ.1 v .S u then
        γ else 0 := (rfl)

/-- Evaluating `sisBlockC` on a single-vertex recovery flip `σⱼ ↦ Function.update σⱼ.1 v .S`. -/
theorem sisBlockC_update_susceptible (γ : ℝ) (k : ℤ) {σᵢ : SISClass V k}
    {σⱼ : SISClass V (k + 1)} {v : V} (hv : σⱼ.1 v = .I)
    (heq : σᵢ.1 = Function.update σⱼ.1 v .S) :
    sisBlockC γ k σᵢ σⱼ = γ := by
  rw [sisBlockC_def, Finset.sum_eq_single v]
  · simp [hv, heq]
  · intro w _ hne
    rw [ite_eq_right_iff]
    rintro ⟨hw, hfun⟩
    exact (hne (eq_of_update_susceptible_eq hw hv (heq.symm.trans (funext hfun)).symm)).elim
  · simp

/-- Entries of `sisBlockC` vanish when `σᵢ` does not arise from `σⱼ` by a single recovery. -/
theorem sisBlockC_eq_zero (γ : ℝ) (k : ℤ) {σᵢ : SISClass V k} {σⱼ : SISClass V (k + 1)}
    (hno : ¬ ∃ v : V, σⱼ.1 v = .I ∧ σᵢ.1 = Function.update σⱼ.1 v .S) :
    sisBlockC γ k σᵢ σⱼ = 0 := by
  rw [sisBlockC_def]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [ite_eq_right_iff]
  rintro ⟨hv, hfun⟩
  exact (hno ⟨v, hv, funext hfun⟩).elim

/-- Exact block extraction: `sisBlockA` agrees with the `(k, k - 1)` block of
`sisForwardMatrix`. -/
theorem sisBlockA_eq_forward (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (k : ℤ)
    (σᵢ : SISClass V k) (σⱼ : SISClass V (k - 1)) :
    sisBlockA H f τ k σᵢ σⱼ = sisForwardMatrix H f τ γ σᵢ.1 σⱼ.1 := by
  have hne : σᵢ.1 ≠ σⱼ.1 := by
    intro h
    have hi := σᵢ.2
    have hj := σⱼ.2
    rw [h] at hi
    omega
  rw [sisForwardMatrix_of_ne H f τ γ hne, sisRate_def, sisBlockA_def]
  have hrec : (∑ v : V, if σⱼ.1 v = .I ∧ ∀ u : V, σᵢ.1 u = Function.update σⱼ.1 v .S u then
      γ else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro ⟨hv, hfun⟩
    have hi := σᵢ.2
    have hj := σⱼ.2
    have hcnt := sisInfectedCount_update_susceptible_int hv
    have heq : σᵢ.1 = Function.update σⱼ.1 v .S := funext hfun
    rw [heq, hcnt] at hi
    omega
  rw [hrec, add_zero]

/-- Exact block extraction: `sisBlockB` agrees with the `(k, k)` diagonal block of
`sisForwardMatrix`. -/
theorem sisBlockB_eq_forward (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (k : ℤ)
    (σᵢ σⱼ : SISClass V k) :
    sisBlockB H f τ γ k σᵢ σⱼ = sisForwardMatrix H f τ γ σᵢ.1 σⱼ.1 := by
  by_cases h : σᵢ = σⱼ
  · subst h
    rw [sisBlockB_diag, sisForwardMatrix_diag]
    have hk : (sisInfectedCount σᵢ.1 : ℝ) = (k : ℝ) := by exact_mod_cast σᵢ.2
    rw [hk]
  · have hne : σᵢ.1 ≠ σⱼ.1 := fun heq ↦ h (Subtype.ext heq)
    rw [sisBlockB_of_ne H f τ γ k h, sisForwardMatrix_of_ne H f τ γ hne]
    refine (sisRate_eq_zero H f τ γ ?_ ?_).symm
    · rintro ⟨v, hv, heq⟩
      have hi := σᵢ.2
      have hj := σⱼ.2
      rw [heq, sisInfectedCount_update_infected_int hv] at hi
      omega
    · rintro ⟨v, hv, heq⟩
      have hi := σᵢ.2
      have hj := σⱼ.2
      rw [heq, sisInfectedCount_update_susceptible_int hv] at hi
      omega

/-- Exact block extraction: `sisBlockC` agrees with the `(k, k + 1)` block of
`sisForwardMatrix`. -/
theorem sisBlockC_eq_forward (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (k : ℤ)
    (σᵢ : SISClass V k) (σⱼ : SISClass V (k + 1)) :
    sisBlockC γ k σᵢ σⱼ = sisForwardMatrix H f τ γ σᵢ.1 σⱼ.1 := by
  have hne : σᵢ.1 ≠ σⱼ.1 := by
    intro h
    have hi := σᵢ.2
    have hj := σⱼ.2
    rw [h] at hi
    omega
  rw [sisForwardMatrix_of_ne H f τ γ hne, sisRate_def, sisBlockC_def]
  have hinf : (∑ v : V, if σⱼ.1 v = .S ∧ ∀ u : V, σᵢ.1 u = Function.update σⱼ.1 v .I u then
      sisNodeInfectionRate H f τ σⱼ.1 v else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro ⟨hv, hfun⟩
    have hi := σᵢ.2
    have hj := σⱼ.2
    have hcnt := sisInfectedCount_update_infected_int hv
    have heq : σᵢ.1 = Function.update σⱼ.1 v .I := funext hfun
    rw [heq, hcnt] at hi
    omega
  rw [hinf, zero_add]

/-- Column sum of `A^k` at `σ ∈ S^(k - 1)` equals `τ * N_{SI}(σ)`. -/
theorem sum_col_sisBlockA (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ)
    (σ : SISClass V (k - 1)) :
    ∑ σ' : SISClass V k, sisBlockA H f τ k σ' σ = τ * sisTotalSI H f σ.1 := by
  simp only [sisBlockA_def]
  rw [Finset.sum_comm, mul_sisTotalSI_eq_sum_nodeRate]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : σ.1 v = .S
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hv).elim)]
    let σ' : SISClass V k := ⟨Function.update σ.1 v .I, by
      have hcnt := sisInfectedCount_update_infected_int hv
      have hσ := σ.2
      omega⟩
    rw [Finset.sum_eq_single σ']
    · simp [σ', hv]
    · intro τ' _ hne
      rw [ite_eq_right_iff]
      rintro ⟨_, hfun⟩
      exact (hne (Subtype.ext (funext hfun))).elim
    · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)]
    refine Finset.sum_eq_zero fun σ' _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro ⟨h, _⟩
    exact (hv h).elim

/-- Column sum of `A^(k + 1)` at `σ ∈ S^k` equals `τ * N_{SI}(σ)`. -/
theorem sum_col_sisBlockA_succ (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ)
    (σ : SISClass V k) :
    ∑ σ' : SISClass V (k + 1),
        sisBlockA H f τ (k + 1) σ' ⟨σ.1, by rw [add_sub_cancel_right]; exact σ.2⟩ =
      τ * sisTotalSI H f σ.1 :=
  sum_col_sisBlockA H f τ (k + 1) ⟨σ.1, by rw [add_sub_cancel_right]; exact σ.2⟩

/-- Column sum of `B^k` at `σ ∈ S^k` equals `-τ * N_{SI}(σ) - γ * k`. -/
theorem sum_col_sisBlockB (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) (k : ℤ)
    (σ : SISClass V k) :
    ∑ σ' : SISClass V k, sisBlockB H f τ γ k σ' σ = -τ * sisTotalSI H f σ.1 - γ * (k : ℝ) := by
  rw [Finset.sum_eq_single σ]
  · exact sisBlockB_diag H f τ γ k σ
  · intro σ' _ hne
    exact sisBlockB_of_ne H f τ γ k hne
  · simp

/-- Column sum of `C^k` at `σ ∈ S^(k + 1)` equals `γ * (k + 1)`. -/
theorem sum_col_sisBlockC (γ : ℝ) (k : ℤ) (σ : SISClass V (k + 1)) :
    ∑ σ' : SISClass V k, sisBlockC γ k σ' σ = γ * ((k + 1 : ℤ) : ℝ) := by
  simp only [sisBlockC_def]
  rw [Finset.sum_comm]
  have hsum : (∑ v : V, ∑ σ' : SISClass V k,
      if σ.1 v = .I ∧ ∀ u : V, σ'.1 u = Function.update σ.1 v .S u then γ else 0) =
      ∑ v : V, if σ.1 v = .I then γ else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : σ.1 v = .I
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hv).elim)]
      let σ' : SISClass V k := ⟨Function.update σ.1 v .S, by
        have hcnt := sisInfectedCount_update_susceptible_int hv
        have hσ := σ.2
        omega⟩
      rw [Finset.sum_eq_single σ']
      · simp [σ', hv]
      · intro τ' _ hne
        rw [ite_eq_right_iff]
        rintro ⟨_, hfun⟩
        exact (hne (Subtype.ext (funext hfun))).elim
      · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)]
      refine Finset.sum_eq_zero fun σ' _ ↦ ?_
      rw [ite_eq_right_iff]
      rintro ⟨h, _⟩
      exact (hv h).elim
  have hcnt : ((Finset.univ.filter (fun v : V ↦ σ.1 v = .I)).card : ℝ) = ((k + 1 : ℤ) : ℝ) := by
    have hσ : (sisInfectedCount σ.1 : ℝ) = ((k + 1 : ℤ) : ℝ) := by exact_mod_cast σ.2
    simpa [sisInfectedCount_def] using hσ
  rw [hsum]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm, hcnt]

/-- Column sum of `C^(k - 1)` at `σ ∈ S^k` equals `γ * k`. -/
theorem sum_col_sisBlockC_pred (γ : ℝ) (k : ℤ) (σ : SISClass V k) :
    ∑ σ' : SISClass V (k - 1),
        sisBlockC γ (k - 1) σ' ⟨σ.1, by rw [sub_add_cancel]; exact σ.2⟩ =
      γ * (k : ℝ) := by
  simpa [sub_add_cancel] using
    sum_col_sisBlockC γ (k - 1) ⟨σ.1, by rw [sub_add_cancel]; exact σ.2⟩

/-- Block column-sum cancellation identity `e_{k+1} A^{k+1} + e_k B^k + e_{k-1} C^{k-1} = 0`. -/
theorem sum_col_sisBlockA_add_B_add_C_eq_zero (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (k : ℤ) (σ : SISClass V k) :
    (∑ σ' : SISClass V (k + 1),
        sisBlockA H f τ (k + 1) σ' ⟨σ.1, by rw [add_sub_cancel_right]; exact σ.2⟩) +
      (∑ σ' : SISClass V k, sisBlockB H f τ γ k σ' σ) +
      (∑ σ' : SISClass V (k - 1),
        sisBlockC γ (k - 1) σ' ⟨σ.1, by rw [sub_add_cancel]; exact σ.2⟩) = 0 := by
  rw [sum_col_sisBlockA_succ, sum_col_sisBlockB, sum_col_sisBlockC_pred]
  ring

private theorem sisForwardMatrix_eq_zero_of_abs_sub_gt (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ : ℝ) {σᵢ σⱼ : V → SISState}
    (hm : (sisInfectedCount σᵢ : ℤ) ≠ (sisInfectedCount σⱼ : ℤ) + 1 ∧
      (sisInfectedCount σᵢ : ℤ) ≠ (sisInfectedCount σⱼ : ℤ) ∧
      (sisInfectedCount σᵢ : ℤ) ≠ (sisInfectedCount σⱼ : ℤ) - 1) :
    sisForwardMatrix H f τ γ σᵢ σⱼ = 0 := by
  have hne : σᵢ ≠ σⱼ := fun h ↦ hm.2.1 (by rw [h])
  rw [sisForwardMatrix_of_ne H f τ γ hne]
  refine sisRate_eq_zero H f τ γ ?_ ?_
  · rintro ⟨v, hv, heq⟩
    have hcnt := sisInfectedCount_update_infected_int hv
    rw [← heq] at hcnt
    exact hm.1 hcnt
  · rintro ⟨v, hv, heq⟩
    have hcnt := sisInfectedCount_update_susceptible_int hv
    rw [← heq] at hcnt
    exact hm.2.2 hcnt

/-- Class-block expansion of `(sisForwardMatrix H f τ γ *ᵥ v) σᵢ.1` for `σᵢ ∈ S^k`. -/
theorem sisForwardMatrix_mulVec_class (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (k : ℤ) (v : (V → SISState) → ℝ) (σᵢ : SISClass V k) :
    (sisForwardMatrix H f τ γ *ᵥ v) σᵢ.1 =
      (sisBlockA H f τ k *ᵥ (fun σ ↦ v σ.1) +
        sisBlockB H f τ γ k *ᵥ (fun σ ↦ v σ.1) +
        sisBlockC γ k *ᵥ (fun σ ↦ v σ.1)) σᵢ := by
  let g : ℤ → ℝ := fun m ↦ ∑ σⱼ : SISClass V m, sisForwardMatrix H f τ γ σᵢ.1 σⱼ.1 * v σⱼ.1
  have hmul : (sisForwardMatrix H f τ γ *ᵥ v) σᵢ.1 =
      ∑ m ∈ Finset.Icc (0 : ℤ) (Fintype.card V), g m := by
    simp only [Matrix.mulVec, dotProduct]
    exact sum_sis_eq_sum_class (fun σⱼ ↦ sisForwardMatrix H f τ γ σᵢ.1 σⱼ * v σⱼ)
  have hg_out : ∀ m : ℤ, m ∉ Finset.Icc (0 : ℤ) (Fintype.card V) → g m = 0 := by
    intro m hm
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with hm0 | hmN
    · have : IsEmpty (SISClass V m) := isEmpty_sisClass_of_neg hm0
      exact Finset.sum_eq_zero fun σⱼ _ ↦ (IsEmpty.false σⱼ).elim
    · have : IsEmpty (SISClass V m) := isEmpty_sisClass_of_gt hmN
      exact Finset.sum_eq_zero fun σⱼ _ ↦ (IsEmpty.false σⱼ).elim
  have hg_far : ∀ m : ℤ, m ∉ ({k - 1, k, k + 1} : Finset ℤ) → g m = 0 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    refine Finset.sum_eq_zero fun σⱼ _ ↦ ?_
    have hz := sisForwardMatrix_eq_zero_of_abs_sub_gt H f τ γ (σᵢ := σᵢ.1) (σⱼ := σⱼ.1)
      ⟨by have := σᵢ.2; have := σⱼ.2; omega,
       by have := σᵢ.2; have := σⱼ.2; omega,
       by have := σᵢ.2; have := σⱼ.2; omega⟩
    rw [hz, zero_mul]
  let S : Finset ℤ := Finset.Icc (0 : ℤ) (Fintype.card V) ∪ ({k - 1, k, k + 1} : Finset ℤ)
  have hIcc_eq : ∑ m ∈ Finset.Icc (0 : ℤ) (Fintype.card V), g m = ∑ m ∈ S, g m :=
    Finset.sum_subset Finset.subset_union_left fun m _ hmNot ↦ hg_out m hmNot
  have htri_eq : ∑ m ∈ ({k - 1, k, k + 1} : Finset ℤ), g m = ∑ m ∈ S, g m :=
    Finset.sum_subset Finset.subset_union_right fun m _ hmNot ↦ hg_far m hmNot
  have hsum3 : ∑ m ∈ ({k - 1, k, k + 1} : Finset ℤ), g m = g (k - 1) + g k + g (k + 1) := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  rw [hmul, hIcc_eq, ← htri_eq, hsum3]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, g]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun σⱼ _ ↦ by rw [sisBlockA_eq_forward H f τ γ k σᵢ σⱼ]
    · exact Finset.sum_congr rfl fun σⱼ _ ↦ by rw [sisBlockB_eq_forward H f τ γ k σᵢ σⱼ]
  · exact Finset.sum_congr rfl fun σⱼ _ ↦ by rw [sisBlockC_eq_forward H f τ γ k σᵢ σⱼ]

/-- Block tridiagonal forward ODE `dX^k/dt = A^k X^{k-1} + B^k X^k + C^k X^{k+1}` on each
infected-count class `SISClass V k`. -/
theorem hasDerivAt_sisClass_vector (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    {X : ℝ → (V → SISState) → ℝ} {t : ℝ}
    (hode : HasDerivAt X (sisForwardMatrix H f τ γ *ᵥ X t) t) (k : ℤ) :
    HasDerivAt (fun u (σ : SISClass V k) ↦ X u σ.1)
      (sisBlockA H f τ k *ᵥ (fun σ ↦ X t σ.1) +
        sisBlockB H f τ γ k *ᵥ (fun σ ↦ X t σ.1) +
        sisBlockC γ k *ᵥ (fun σ ↦ X t σ.1)) t := by
  rw [hasDerivAt_pi]
  intro σᵢ
  exact (hasDerivAt_pi.mp hode σᵢ.1).congr_deriv
    (sisForwardMatrix_mulVec_class H f τ γ k (X t) σᵢ)

end PartitionBlocks

/-! ### 5. Theorem 5: Expected compartment dynamics `[S]` and `[I]` -/

section TheoremFive

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_mulVec_eq_sum_col {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (v : β → ℝ) :
    ∑ i : α, (M *ᵥ v) i = ∑ j : β, (∑ i : α, M i j) * v j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]

private theorem sum_sisClass_colA (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ)
    (x : (V → SISState) → ℝ) (k : ℤ) :
    ∑ σ : SISClass V k,
        (∑ σ' : SISClass V (k + 1),
          sisBlockA H f τ (k + 1) σ' ⟨σ.1, by rw [add_sub_cancel_right]; exact σ.2⟩) *
          x σ.1 =
      τ * ∑ σ : SISClass V k, sisTotalSI H f σ.1 * x σ.1 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [sum_col_sisBlockA_succ, mul_assoc]

private theorem sum_sisClass_colC (γ : ℝ) (x : (V → SISState) → ℝ) (k : ℤ) :
    ∑ σ : SISClass V k,
        (∑ σ' : SISClass V (k - 1),
          sisBlockC γ (k - 1) σ' ⟨σ.1, by rw [sub_add_cancel]; exact σ.2⟩) * x σ.1 =
      γ * ((k : ℝ) * ∑ σ : SISClass V k, x σ.1) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [sum_col_sisBlockC_pred, mul_assoc]

private theorem sum_class_weighted_blocks (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (x : (V → SISState) → ℝ) (w : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), w k *
      ∑ σᵢ : SISClass V k,
        (sisBlockA H f τ k *ᵥ (fun σ ↦ x σ.1) +
          sisBlockB H f τ γ k *ᵥ (fun σ ↦ x σ.1) +
          sisBlockC γ k *ᵥ (fun σ ↦ x σ.1)) σᵢ =
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V),
        ((w (k + 1) - w k) * (τ * ∑ σ : SISClass V k, sisTotalSI H f σ.1 * x σ.1) +
         (w (k - 1) - w k) * (γ * ((k : ℝ) * ∑ σ : SISClass V k, x σ.1))) := by
  let a : ℤ → ℝ := fun k ↦
    ∑ σ : SISClass V k,
      (∑ σ' : SISClass V (k + 1),
        sisBlockA H f τ (k + 1) σ' ⟨σ.1, by rw [add_sub_cancel_right]; exact σ.2⟩) * x σ.1
  let b : ℤ → ℝ := fun k ↦
    ∑ σ : SISClass V k, (∑ σ' : SISClass V k, sisBlockB H f τ γ k σ' σ) * x σ.1
  let c : ℤ → ℝ := fun k ↦
    ∑ σ : SISClass V k,
      (∑ σ' : SISClass V (k - 1),
        sisBlockC γ (k - 1) σ' ⟨σ.1, by rw [sub_add_cancel]; exact σ.2⟩) * x σ.1
  have ha_eq : ∀ k : ℤ, a k = τ * ∑ σ : SISClass V k, sisTotalSI H f σ.1 * x σ.1 :=
    sum_sisClass_colA H f τ x
  have hc_eq : ∀ k : ℤ, c k = γ * ((k : ℝ) * ∑ σ : SISClass V k, x σ.1) :=
    sum_sisClass_colC γ x
  have ha_neg : ∀ k : ℤ, k < 0 → a k = 0 := fun k hk ↦ by
    have : IsEmpty (SISClass V k) := isEmpty_sisClass_of_neg hk
    exact Finset.sum_eq_zero fun σ _ ↦ (IsEmpty.false σ).elim
  have ha_ge : ∀ k : ℤ, (Fintype.card V : ℤ) ≤ k → a k = 0 := fun k hk ↦ by
    have : IsEmpty (SISClass V (k + 1)) := isEmpty_sisClass_of_gt (by omega)
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hz : ∑ σ' : SISClass V (k + 1),
        sisBlockA H f τ (k + 1) σ' ⟨σ.1, by rw [add_sub_cancel_right]; exact σ.2⟩ = 0 :=
      Finset.sum_eq_zero fun σ' _ ↦ (IsEmpty.false σ').elim
    rw [hz, zero_mul]
  have hc_le : ∀ k : ℤ, k ≤ 0 → c k = 0 := fun k hk ↦ by
    have : IsEmpty (SISClass V (k - 1)) := isEmpty_sisClass_of_neg (by omega)
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hz : ∑ σ' : SISClass V (k - 1),
        sisBlockC γ (k - 1) σ' ⟨σ.1, by rw [sub_add_cancel]; exact σ.2⟩ = 0 :=
      Finset.sum_eq_zero fun σ' _ ↦ (IsEmpty.false σ').elim
    rw [hz, zero_mul]
  have hc_gt : ∀ k : ℤ, (Fintype.card V : ℤ) < k → c k = 0 := fun k hk ↦ by
    have : IsEmpty (SISClass V k) := isEmpty_sisClass_of_gt hk
    exact Finset.sum_eq_zero fun σ _ ↦ (IsEmpty.false σ).elim
  have hsplit : (∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), w k *
      ∑ σᵢ : SISClass V k,
        (sisBlockA H f τ k *ᵥ (fun σ ↦ x σ.1) +
          sisBlockB H f τ γ k *ᵥ (fun σ ↦ x σ.1) +
          sisBlockC γ k *ᵥ (fun σ ↦ x σ.1)) σᵢ) =
      (∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), w k * a (k - 1)) +
      (∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), w k * b k) +
      (∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), w k * c (k + 1)) := by
    have hterm : ∀ k : ℤ, w k *
        ∑ σᵢ : SISClass V k,
          (sisBlockA H f τ k *ᵥ (fun σ ↦ x σ.1) +
            sisBlockB H f τ γ k *ᵥ (fun σ ↦ x σ.1) +
            sisBlockC γ k *ᵥ (fun σ ↦ x σ.1)) σᵢ =
        w k * a (k - 1) + w k * b k + w k * c (k + 1) := by
      intro k
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      have hA : ∑ σᵢ : SISClass V k, (sisBlockA H f τ k *ᵥ (fun σ ↦ x σ.1)) σᵢ = a (k - 1) := by
        rw [sum_mulVec_eq_sum_col, ha_eq (k - 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [sum_col_sisBlockA, mul_assoc]
      have hB : ∑ σᵢ : SISClass V k, (sisBlockB H f τ γ k *ᵥ (fun σ ↦ x σ.1)) σᵢ = b k :=
        sum_mulVec_eq_sum_col (sisBlockB H f τ γ k) (fun σ ↦ x σ.1)
      have hC : ∑ σᵢ : SISClass V k, (sisBlockC γ k *ᵥ (fun σ ↦ x σ.1)) σᵢ = c (k + 1) := by
        rw [sum_mulVec_eq_sum_col, hc_eq (k + 1), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [sum_col_sisBlockC, mul_assoc]
      rw [hA, hB, hC]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
  let N : ℤ := (Fintype.card V : ℤ)
  have hshiftA : ∑ k ∈ Finset.Icc (0 : ℤ) N, w k * a (k - 1) =
      ∑ k ∈ Finset.Icc (0 : ℤ) N, w (k + 1) * a k := by
    have hbij : ∑ k ∈ Finset.Icc (0 : ℤ) N, w k * a (k - 1) =
        ∑ k ∈ Finset.Icc (-1 : ℤ) (N - 1), w (k + 1) * a k :=
      Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
          by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
          by have := Finset.mem_Icc.mp hk; omega⟩, by ring⟩)
        (fun k _ ↦ by ring_nf)
    have hs1 : ∑ k ∈ Finset.Icc (-1 : ℤ) (N - 1), w (k + 1) * a k =
        ∑ k ∈ Finset.Icc (-1 : ℤ) (N + 1), w (k + 1) * a k := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · omega
      · rw [ha_ge k (by omega), mul_zero]
    have hs2 : ∑ k ∈ Finset.Icc (0 : ℤ) N, w (k + 1) * a k =
        ∑ k ∈ Finset.Icc (-1 : ℤ) (N + 1), w (k + 1) * a k := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [ha_neg k (by omega), mul_zero]
      · rw [ha_ge k (by omega), mul_zero]
    rw [hbij, hs1, hs2]
  have hshiftC : ∑ k ∈ Finset.Icc (0 : ℤ) N, w k * c (k + 1) =
      ∑ k ∈ Finset.Icc (0 : ℤ) N, w (k - 1) * c k := by
    have hbij : ∑ k ∈ Finset.Icc (0 : ℤ) N, w k * c (k + 1) =
        ∑ k ∈ Finset.Icc (1 : ℤ) (N + 1), w (k - 1) * c k :=
      Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
          by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
          by have := Finset.mem_Icc.mp hk; omega⟩, by ring⟩)
        (fun k _ ↦ by ring_nf)
    have hs1 : ∑ k ∈ Finset.Icc (1 : ℤ) (N + 1), w (k - 1) * c k =
        ∑ k ∈ Finset.Icc (-1 : ℤ) (N + 1), w (k - 1) * c k := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [hc_le k (by omega), mul_zero]
      · omega
    have hs2 : ∑ k ∈ Finset.Icc (0 : ℤ) N, w (k - 1) * c k =
        ∑ k ∈ Finset.Icc (-1 : ℤ) (N + 1), w (k - 1) * c k := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [hc_le k (by omega), mul_zero]
      · rw [hc_gt k (by omega), mul_zero]
    rw [hbij, hs1, hs2]
  have habc : ∀ k : ℤ, a k + b k + c k = 0 := by
    intro k
    simp only [a, b, c, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hcol := sum_col_sisBlockA_add_B_add_C_eq_zero H f τ γ k σ
    rw [← add_mul, ← add_mul, hcol, zero_mul]
  rw [hsplit, hshiftA, hshiftC, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hb : b k = -a k - c k := by linarith [habc k]
  rw [← ha_eq k, ← hc_eq k]
  change w (k + 1) * a k + w k * b k + w (k - 1) * c k =
    (w (k + 1) - w k) * a k + (w (k - 1) - w k) * c k
  rw [hb]
  ring

/-- Class-sum algebraic identity for `d[S]/dt = γ[I] - τ[SI]` across partition blocks. -/
theorem sum_class_forward_sisExpectedS (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (x : (V → SISState) → ℝ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), ((Fintype.card V : ℝ) - k) *
      ∑ σᵢ : SISClass V k,
        (sisBlockA H f τ k *ᵥ (fun σ ↦ x σ.1) +
          sisBlockB H f τ γ k *ᵥ (fun σ ↦ x σ.1) +
          sisBlockC γ k *ᵥ (fun σ ↦ x σ.1)) σᵢ =
      γ * sisExpectedI x - τ * sisExpectedSI H f x := by
  rw [sum_class_weighted_blocks H f τ γ x (fun k ↦ (Fintype.card V : ℝ) - k)]
  have hterm : ∀ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V),
      (((Fintype.card V : ℝ) - ((k + 1 : ℤ) : ℝ)) - ((Fintype.card V : ℝ) - k)) *
        (τ * ∑ σ : SISClass V k, sisTotalSI H f σ.1 * x σ.1) +
      (((Fintype.card V : ℝ) - ((k - 1 : ℤ) : ℝ)) - ((Fintype.card V : ℝ) - k)) *
        (γ * ((k : ℝ) * ∑ σ : SISClass V k, x σ.1)) =
      γ * ((k : ℝ) * ∑ σ : SISClass V k, x σ.1) -
        τ * ∑ σ : SISClass V k, sisTotalSI H f σ.1 * x σ.1 := by
    intro k _
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← sisExpectedI_eq_sum_class, ← sisExpectedSI_eq_sum_class]

/-- Class-sum algebraic identity for `d[I]/dt = -γ[I] + τ[SI]` across partition blocks. -/
theorem sum_class_forward_sisExpectedI (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (x : (V → SISState) → ℝ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), (k : ℝ) *
      ∑ σᵢ : SISClass V k,
        (sisBlockA H f τ k *ᵥ (fun σ ↦ x σ.1) +
          sisBlockB H f τ γ k *ᵥ (fun σ ↦ x σ.1) +
          sisBlockC γ k *ᵥ (fun σ ↦ x σ.1)) σᵢ =
      -γ * sisExpectedI x + τ * sisExpectedSI H f x := by
  rw [sum_class_weighted_blocks H f τ γ x (fun k ↦ (k : ℝ))]
  have hterm : ∀ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V),
      (((k + 1 : ℤ) : ℝ) - k) * (τ * ∑ σ : SISClass V k, sisTotalSI H f σ.1 * x σ.1) +
      (((k - 1 : ℤ) : ℝ) - k) * (γ * ((k : ℝ) * ∑ σ : SISClass V k, x σ.1)) =
      -(γ * ((k : ℝ) * ∑ σ : SISClass V k, x σ.1)) +
        τ * ∑ σ : SISClass V k, sisTotalSI H f σ.1 * x σ.1 := by
    intro k _
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← sisExpectedI_eq_sum_class,
    ← sisExpectedSI_eq_sum_class]
  ring

private theorem hasDerivAt_sisClass_weighted_sum (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    {X : ℝ → (V → SISState) → ℝ} {t : ℝ}
    (hode : HasDerivAt X (sisForwardMatrix H f τ γ *ᵥ X t) t) (w : ℤ → ℝ) :
    HasDerivAt (fun u ↦ ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V),
        w k * ∑ σ : SISClass V k, X u σ.1)
      (∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), w k *
        ∑ σᵢ : SISClass V k,
          (sisBlockA H f τ k *ᵥ (fun σ ↦ X t σ.1) +
            sisBlockB H f τ γ k *ᵥ (fun σ ↦ X t σ.1) +
            sisBlockC γ k *ᵥ (fun σ ↦ X t σ.1)) σᵢ) t := by
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hvec := hasDerivAt_sisClass_vector H f τ γ hode k
  have hsum : HasDerivAt (fun u ↦ ∑ σ : SISClass V k, X u σ.1)
      (∑ σᵢ : SISClass V k,
        (sisBlockA H f τ k *ᵥ (fun σ ↦ X t σ.1) +
          sisBlockB H f τ γ k *ᵥ (fun σ ↦ X t σ.1) +
          sisBlockC γ k *ᵥ (fun σ ↦ X t σ.1)) σᵢ) t :=
    HasDerivAt.fun_sum fun σ _ ↦ hasDerivAt_pi.mp hvec σ
  exact hsum.const_mul (w k)

/-- Derivative of the expected susceptible count `[S]` along any solution `X` of the SIS
forward ODE `dX/dt = P *ᵥ X`: `d[S]/dt = γ[I] - τ[SI]`. -/
theorem hasDerivAt_sisExpectedS_of_forwardODE (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    {X : ℝ → (V → SISState) → ℝ} {t : ℝ}
    (hode : HasDerivAt X (sisForwardMatrix H f τ γ *ᵥ X t) t) :
    HasDerivAt (fun u ↦ sisExpectedS (X u))
      (γ * sisExpectedI (X t) - τ * sisExpectedSI H f (X t)) t := by
  have hfun : (fun u ↦ sisExpectedS (X u)) = fun u ↦
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), ((Fintype.card V : ℝ) - k) *
        ∑ σ : SISClass V k, X u σ.1 := by
    ext u
    exact sisExpectedS_eq_sum_class (X u)
  rw [hfun]
  exact (hasDerivAt_sisClass_weighted_sum H f τ γ hode
    (fun k ↦ (Fintype.card V : ℝ) - k)).congr_deriv
      (sum_class_forward_sisExpectedS H f τ γ (X t))

/-- Derivative of the expected infected count `[I]` along any solution `X` of the SIS forward
ODE `dX/dt = P *ᵥ X`: `d[I]/dt = -γ[I] + τ[SI]`. -/
theorem hasDerivAt_sisExpectedI_of_forwardODE (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    {X : ℝ → (V → SISState) → ℝ} {t : ℝ}
    (hode : HasDerivAt X (sisForwardMatrix H f τ γ *ᵥ X t) t) :
    HasDerivAt (fun u ↦ sisExpectedI (X u))
      (-γ * sisExpectedI (X t) + τ * sisExpectedSI H f (X t)) t := by
  have hfun : (fun u ↦ sisExpectedI (X u)) = fun u ↦
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), (k : ℝ) * ∑ σ : SISClass V k, X u σ.1 := by
    ext u
    exact sisExpectedI_eq_sum_class (X u)
  rw [hfun]
  exact (hasDerivAt_sisClass_weighted_sum H f τ γ hode (fun k ↦ (k : ℝ))).congr_deriv
    (sum_class_forward_sisExpectedI H f τ γ (X t))

/-- Total mass conservation along any solution of the SIS forward ODE: `d(∑ X)/dt = 0`. -/
theorem hasDerivAt_sisSum_of_forwardODE (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    {X : ℝ → (V → SISState) → ℝ} {t : ℝ}
    (hode : HasDerivAt X (sisForwardMatrix H f τ γ *ᵥ X t) t) :
    HasDerivAt (fun u ↦ ∑ σ : V → SISState, X u σ) 0 t := by
  have hobs := hasDerivAt_observable_of_forwardODE t hode (fun _ ↦ 1)
  simp only [one_mul] at hobs
  refine hobs.congr_deriv ?_
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [sum_col_sisForwardMatrix_eq_zero, zero_mul]

/-- Alternative derivation of `d[S]/dt + d[I]/dt = 0` from conservation `E[S + I] = N * ∑ X`. -/
theorem hasDerivAt_sisExpectedS_add_sisExpectedI_of_forwardODE (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ : ℝ) {X : ℝ → (V → SISState) → ℝ} {t : ℝ}
    (hode : HasDerivAt X (sisForwardMatrix H f τ γ *ᵥ X t) t) :
    HasDerivAt (fun u ↦ sisExpectedS (X u) + sisExpectedI (X u)) 0 t := by
  have hfun : (fun u ↦ sisExpectedS (X u) + sisExpectedI (X u)) = fun u ↦
      (Fintype.card V : ℝ) * ∑ σ : V → SISState, X u σ := by
    ext u
    exact sisExpectedS_add_sisExpectedI (X u)
  rw [hfun]
  simpa using (hasDerivAt_sisSum_of_forwardODE H f τ γ hode).const_mul (Fintype.card V : ℝ)

/-! ### 6. Markov semigroup evolution and conservation -/

/-- Forward distribution evolution `t ↦ p₀ ᵥ* exp (t • sisGenerator H f τ γ)` in the SIS
model. -/
noncomputable def sisDist (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (p₀ : (V → SISState) → ℝ) (t : ℝ) : (V → SISState) → ℝ :=
  p₀ ᵥ* NormedSpace.exp (t • sisGenerator H f τ γ)

/-- Definitional expansion of `sisDist`. -/
theorem sisDist_def (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (p₀ : (V → SISState) → ℝ) (t : ℝ) :
    sisDist H f τ γ p₀ t = p₀ ᵥ* NormedSpace.exp (t • sisGenerator H f τ γ) := (rfl)

/-- At time `t = 0`, `sisDist` recovers the initial distribution `p₀`. -/
@[simp]
theorem sisDist_zero (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (p₀ : (V → SISState) → ℝ) :
    sisDist H f τ γ p₀ 0 = p₀ := by
  rw [sisDist_def, zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one]

/-- The semigroup distribution `sisDist` solves the SIS Kolmogorov forward ODE at every
`t : ℝ`. -/
theorem hasDerivAt_sisDist (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (p₀ : (V → SISState) → ℝ) (t : ℝ) :
    HasDerivAt (sisDist H f τ γ p₀)
      (sisForwardMatrix H f τ γ *ᵥ sisDist H f τ γ p₀ t) t := by
  have hfun : sisDist H f τ γ p₀ =
      fun u ↦ p₀ ᵥ* NormedSpace.exp (u • sisGenerator H f τ γ) := by
    ext u
    rw [sisDist_def]
  rw [sisDist_def, sisForwardMatrix_def, hfun]
  exact hasDerivAt_forwardSemigroup (sisGenerator H f τ γ) p₀ t

/-- For `t ≥ 0`, `sisDist` preserves probability distributions under nonnegative rates. -/
theorem isProbDist_sisDist (H : Hypergraph V) {f : ℤ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f (n : ℤ))
    {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) {p₀ : (V → SISState) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsProbDist (sisDist H f τ γ p₀ t) :=
  isProbDist_forwardSemigroup (sisGenerator_isMarkovGenerator H hf hτ hγ) hp₀ ht

/-- Expected susceptible count derivative along the SIS Markov semigroup. -/
theorem hasDerivAt_sisExpectedS_semigroup (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (p₀ : (V → SISState) → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ sisExpectedS (sisDist H f τ γ p₀ u))
      (γ * sisExpectedI (sisDist H f τ γ p₀ t) -
        τ * sisExpectedSI H f (sisDist H f τ γ p₀ t)) t :=
  hasDerivAt_sisExpectedS_of_forwardODE H f τ γ (hasDerivAt_sisDist H f τ γ p₀ t)

/-- Expected infected count derivative along the SIS Markov semigroup. -/
theorem hasDerivAt_sisExpectedI_semigroup (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ)
    (p₀ : (V → SISState) → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ sisExpectedI (sisDist H f τ γ p₀ u))
      (-γ * sisExpectedI (sisDist H f τ γ p₀ t) +
        τ * sisExpectedSI H f (sisDist H f τ γ p₀ t)) t :=
  hasDerivAt_sisExpectedI_of_forwardODE H f τ γ (hasDerivAt_sisDist H f τ γ p₀ t)

/-- Conservation law `[S](t) + [I](t) = N` along the SIS Markov semigroup for `t ≥ 0`. -/
theorem sisExpectedS_add_sisExpectedI_sisDist (H : Hypergraph V) {f : ℤ → ℝ}
    (hf : ∀ n : ℕ, 0 ≤ f (n : ℤ)) {τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ)
    {p₀ : (V → SISState) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {t : ℝ} (ht : 0 ≤ t) :
    sisExpectedS (sisDist H f τ γ p₀ t) + sisExpectedI (sisDist H f τ γ p₀ t) =
      (Fintype.card V : ℝ) :=
  sisExpectedS_add_sisExpectedI_of_isProbDist (isProbDist_sisDist H hf hτ hγ hp₀ ht)

end TheoremFive

/-! ### 7. Concrete nontrivial positive witness on `Fin 3` -/

section WitnessFin3

/-- Three-vertex hypergraph with a single `3`-element hyperedge `{0, 1, 2}`. -/
def fin3Hypergraph : Hypergraph (Fin 3) :=
  (Hypergraph.completeOn (Set.univ : Set (Fin 3))).spanningSub {Set.univ}

/-- Definitional expansion of `fin3Hypergraph`. -/
theorem fin3Hypergraph_def :
    fin3Hypergraph =
      (Hypergraph.completeOn (Set.univ : Set (Fin 3))).spanningSub {Set.univ} := (rfl)

/-- The hyperedge set of `fin3Hypergraph` is `{Set.univ}`. -/
@[simp]
theorem fin3Hypergraph_edgeSet : E(fin3Hypergraph) = {Set.univ} := by
  rw [fin3Hypergraph_def]
  exact Hypergraph.spanningSub_eq_of_subset fun e he ↦ by
    rw [Set.mem_singleton_iff] at he
    rw [he, Hypergraph.mem_completeOn]

/-- Concrete initial configuration on `Fin 3` with vertex `0` infected and vertices `1, 2`
susceptible. -/
def fin3InitState : Fin 3 → SISState := fun i ↦ if i = 0 then .I else .S

/-- Definitional expansion of `fin3InitState`. -/
theorem fin3InitState_def : fin3InitState = fun i : Fin 3 ↦ if i = 0 then .I else .S := (rfl)

/-- Pointwise evaluation of `fin3InitState`. -/
@[simp]
theorem fin3InitState_apply (i : Fin 3) : fin3InitState i = if i = 0 then .I else .S := (rfl)

/-- Point-mass initial probability distribution concentrated at `fin3InitState`. -/
def fin3InitDist : (Fin 3 → SISState) → ℝ := fun σ ↦ if σ = fin3InitState then 1 else 0

/-- Definitional expansion of `fin3InitDist`. -/
theorem fin3InitDist_def :
    fin3InitDist = fun σ : Fin 3 → SISState ↦ if σ = fin3InitState then 1 else 0 := (rfl)

/-- Pointwise evaluation of `fin3InitDist`. -/
@[simp]
theorem fin3InitDist_apply (σ : Fin 3 → SISState) :
    fin3InitDist σ = if σ = fin3InitState then 1 else 0 := (rfl)

/-- `fin3InitDist` is a valid probability distribution. -/
theorem isProbDist_fin3InitDist : ProbabilityTheory.IsProbDist fin3InitDist := by
  rw [fin3InitDist_def]
  exact ProbabilityTheory.isProbDist_ite_eq fin3InitState

private theorem fin3InitState_infectedCount : sisInfectedCount fin3InitState = 1 := by
  rw [sisInfectedCount_def]
  have hfilt : Finset.univ.filter (fun v : Fin 3 ↦ fin3InitState v = .I) = {0} := by
    ext v
    fin_cases v <;> simp
  rw [hfilt, Finset.card_singleton]

private theorem fin3InitState_susceptibleCount : sisSusceptibleCount fin3InitState = 2 := by
  have h := sisSusceptibleCount_add_sisInfectedCount fin3InitState
  rw [fin3InitState_infectedCount, Fintype.card_fin] at h
  omega

private theorem fin3InitState_totalSI :
    sisTotalSI fin3Hypergraph (fun n : ℤ ↦ (n : ℝ)) fin3InitState = 2 := by
  have hinc : ∀ v : Fin 3, incEdgeFinset fin3Hypergraph v = {Set.univ} := by
    intro v
    ext e
    simp only [mem_incEdgeFinset, fin3Hypergraph_edgeSet, Set.mem_singleton_iff,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.mem_univ v⟩⟩
  have hset : {v : Fin 3 | v ∈ (Set.univ : Set (Fin 3)) ∧ fin3InitState v = .I} = {0} := by
    ext v
    fin_cases v <;> simp
  have hcard : sisInfectedInEdge fin3InitState Set.univ = 1 := by
    rw [sisInfectedInEdge_def, hset, Set.ncard_singleton]
  rw [sisTotalSI_def]
  simp only [hinc, Finset.sum_singleton, hcard, Nat.cast_one, Int.cast_one]
  rw [Fin.sum_univ_three]
  simp only [fin3InitState_apply]
  norm_num

/-- Simultaneous nontrivial witness on `Fin 3` satisfying `IsMarkovGenerator`, `IsProbDist`
at all `t ≥ 0`, the forward ODE, expected `[S]` and `[I]` derivatives, mass conservation
`[S] + [I] = 3`, and nonvanishing initial rates `[S](0) = 2`, `[I](0) = 1`, `[SI](0) = 2`. -/
theorem fin3SISWitness :
    let f : ℤ → ℝ := fun n ↦ (n : ℝ)
    (sisGenerator fin3Hypergraph f 1 1).IsMarkovGenerator ∧
      (∀ t : ℝ, 0 ≤ t →
        ProbabilityTheory.IsProbDist (sisDist fin3Hypergraph f 1 1 fin3InitDist t) ∧
          sisExpectedS (sisDist fin3Hypergraph f 1 1 fin3InitDist t) +
            sisExpectedI (sisDist fin3Hypergraph f 1 1 fin3InitDist t) = 3) ∧
      (∀ t : ℝ,
        HasDerivAt (sisDist fin3Hypergraph f 1 1 fin3InitDist)
          (sisForwardMatrix fin3Hypergraph f 1 1 *ᵥ
            sisDist fin3Hypergraph f 1 1 fin3InitDist t) t ∧
        HasDerivAt (fun u ↦ sisExpectedS (sisDist fin3Hypergraph f 1 1 fin3InitDist u))
          (1 * sisExpectedI (sisDist fin3Hypergraph f 1 1 fin3InitDist t) -
            1 * sisExpectedSI fin3Hypergraph f (sisDist fin3Hypergraph f 1 1 fin3InitDist t)) t ∧
        HasDerivAt (fun u ↦ sisExpectedI (sisDist fin3Hypergraph f 1 1 fin3InitDist u))
          (-1 * sisExpectedI (sisDist fin3Hypergraph f 1 1 fin3InitDist t) +
            1 * sisExpectedSI fin3Hypergraph f (sisDist fin3Hypergraph f 1 1 fin3InitDist t))
          t) ∧
      (sisExpectedS (sisDist fin3Hypergraph f 1 1 fin3InitDist 0) = 2 ∧
        sisExpectedI (sisDist fin3Hypergraph f 1 1 fin3InitDist 0) = 1 ∧
        sisExpectedSI fin3Hypergraph f (sisDist fin3Hypergraph f 1 1 fin3InitDist 0) = 2) := by
  intro f
  have hf : ∀ n : ℕ, 0 ≤ f (n : ℤ) := fun n ↦ by
    dsimp only [f]
    exact_mod_cast Nat.zero_le n
  refine ⟨sisGenerator_isMarkovGenerator fin3Hypergraph hf zero_le_one zero_le_one,
    fun t ht ↦ ⟨isProbDist_sisDist fin3Hypergraph hf zero_le_one zero_le_one
        isProbDist_fin3InitDist ht, ?_⟩,
    fun t ↦ ⟨hasDerivAt_sisDist fin3Hypergraph f 1 1 fin3InitDist t,
      hasDerivAt_sisExpectedS_semigroup fin3Hypergraph f 1 1 fin3InitDist t,
      hasDerivAt_sisExpectedI_semigroup fin3Hypergraph f 1 1 fin3InitDist t⟩, ?_⟩
  · simpa using sisExpectedS_add_sisExpectedI_sisDist fin3Hypergraph hf zero_le_one zero_le_one
      isProbDist_fin3InitDist ht
  · rw [sisDist_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [sisExpectedS_def]
      simp [fin3InitState_susceptibleCount]
    · rw [sisExpectedI_def]
      simp [fin3InitState_infectedCount]
    · dsimp only [f]
      rw [sisExpectedSI_def]
      simp [fin3InitState_totalSI]

end WitnessFin3

end

end Papers.arxiv_2112_15427

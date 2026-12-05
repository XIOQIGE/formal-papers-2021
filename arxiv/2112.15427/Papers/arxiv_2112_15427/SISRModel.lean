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

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact SISR Epidemic Model on Hypergraphs

Exact continuous-time Markov chain formulation of the three-state `{S, I, D}` hypergraph SISR
model from `arXiv:2112.15427v1`, including the transition rate kernel, conservative Markov
generator, forward Kolmogorov matrix, block decompositions on the state classes `S^k` and `R^k`,
expected-count differential equations (Theorem 6), forward semigroup specializations, and a
concrete nontrivial `Fin 3` witness.

## Main declarations

* `Papers.arxiv_2112_15427.sisrRate`, `Papers.arxiv_2112_15427.hasNonnegOffDiag_sisrRate`,
  `Papers.arxiv_2112_15427.sisrRate_eq_zero_of_no_infected_neighbor`: off-diagonal jump rates
  for `S → I` infection, `I → S` recovery, and `I → D` deactivation.
* `Papers.arxiv_2112_15427.sisrGenerator`,
  `Papers.arxiv_2112_15427.sisrGenerator_isMarkovGenerator`,
  `Papers.arxiv_2112_15427.sisrForwardMatrix`,
  `Papers.arxiv_2112_15427.sisrForwardMatrix_diag`: conservative Markov jump generator and
  transposed forward Kolmogorov matrix.
* `Papers.arxiv_2112_15427.sisrBlockA1`, `Papers.arxiv_2112_15427.sisrBlockB1`,
  `Papers.arxiv_2112_15427.sisrBlockC1`,
  `Papers.arxiv_2112_15427.hasDerivAt_sisrClassIVec_of_forwardODE`: `S^k`-indexed block matrices
  and block ODE `dX^k/dt = A_1^k X^{k-1} + B_1^k X^k + C_1^k X^{k+1}`.
* `Papers.arxiv_2112_15427.sisrBlockM`, `Papers.arxiv_2112_15427.sisrBlockN`,
  `Papers.arxiv_2112_15427.sisrBlockL`, `Papers.arxiv_2112_15427.sum_col_sisrBlockN`,
  `Papers.arxiv_2112_15427.hasDerivAt_sisrClassSVec_of_forwardODE`: `R^k`-indexed block matrices
  (explicitly retaining off-diagonal `I → D` transitions inside `sisrBlockN`) and block ODE
  `dY^k/dt = M^k Y^{k-1} + N^k Y^k + L^k Y^{k+1}`.
* `Papers.arxiv_2112_15427.hasDerivAt_sisrExpectedI_of_forwardODE`,
  `Papers.arxiv_2112_15427.hasDerivAt_sisrExpectedS_of_forwardODE`,
  `Papers.arxiv_2112_15427.hasDerivAt_sisrExpectedD_of_forwardODE`: Theorem 6 mean-value
  evolution equations and forward semigroup specializations (`sisrDist`).

## Source correspondence

* `Paperarxiv.tex:128-137` (Definition 7): `sisrRate` (repaired from `S` to `I → D` deactivation
  matching `Paperarxiv.tex:134` and Theorem 6).
* `Paperarxiv.tex:140-160`: `sisrBlockA1`, `sisrBlockB1`, `sisrBlockC1`, `sisrBlockM`,
  `sisrBlockN`, `sisrBlockL`, and block ODEs `hasDerivAt_sisrClassIVec_of_forwardODE` and
  `hasDerivAt_sisrClassSVec_of_forwardODE`.
* `Paperarxiv.tex:164-206` (Theorem 6): `hasDerivAt_sisrExpectedI_of_forwardODE`,
  `hasDerivAt_sisrExpectedS_of_forwardODE`, `hasDerivAt_sisrExpectedD_of_forwardODE`, and
  `sisrDist` specializations.

## Formalization Notes

None; see `Errata.lean`.
-/

namespace Papers.arxiv_2112_15427

open Hypergraph
open scoped BigOperators Matrix

public section

/-! ### 1. Single-vertex update identities and compartment counts -/

section UpdateHelpers

variable {V : Type*} [DecidableEq V]

/-- Updating a vertex to a strictly different `SISRState` produces a distinct configuration. -/
theorem sisrState_update_ne_self {σ : V → SISRState} {v : V} {a : SISRState} (h : σ v ≠ a) :
    Function.update σ v a ≠ σ := fun heq ↦ by
  have := congrFun heq v
  simp only [Function.update_self] at this
  exact h this.symm

/-- Two single-vertex transitions from `σ` that change the updated vertex agree iff they update
the same vertex to the same state. -/
theorem update_eq_update_iff_of_ne {σ : V → SISRState} {v w : V} {a b : SISRState}
    (hv : σ v ≠ a) (hw : σ w ≠ b) :
    Function.update σ v a = Function.update σ w b ↔ v = w ∧ a = b := by
  constructor
  · intro heq
    have hvw : v = w := by
      by_contra hne
      have := congrFun heq v
      simp only [Function.update_self, Function.update_of_ne hne] at this
      exact hv this.symm
    subst hvw
    exact ⟨rfl, by simpa using congrFun heq v⟩
  · rintro ⟨rfl, rfl⟩; rfl

end UpdateHelpers

section UpdateCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem card_filter_update_eq_add_one (σ : V → SISRState) (v : V) (s : SISRState)
    (hvs : σ v ≠ s) :
    (Finset.univ.filter (fun w ↦ Function.update σ v s w = s)).card =
      (Finset.univ.filter (fun w ↦ σ w = s)).card + 1 := by
  have hv : v ∉ Finset.univ.filter (fun w ↦ σ w = s) := by simp [hvs]
  have hf : Finset.univ.filter (fun w ↦ Function.update σ v s w = s) =
      insert v (Finset.univ.filter (fun w ↦ σ w = s)) := by
    ext w; by_cases hwv : w = v <;> simp [hwv]
  rw [hf, Finset.card_insert_of_notMem hv]

private theorem card_filter_update_eq_sub_one (σ : V → SISRState) (v : V) (s s' : SISRState)
    (hvs : σ v = s) (hne : s' ≠ s) :
    (Finset.univ.filter (fun w ↦ Function.update σ v s' w = s)).card + 1 =
      (Finset.univ.filter (fun w ↦ σ w = s)).card := by
  have hv : v ∈ Finset.univ.filter (fun w ↦ σ w = s) := by simp [hvs]
  have hf : Finset.univ.filter (fun w ↦ Function.update σ v s' w = s) =
      (Finset.univ.filter (fun w ↦ σ w = s)).erase v := by
    ext w; by_cases hwv : w = v <;> simp [hwv, hne]
  rw [hf, Finset.card_erase_add_one hv]

private theorem card_filter_update_eq_of_ne (σ : V → SISRState) (v : V) (s s' : SISRState)
    (hvs : σ v ≠ s) (hne : s' ≠ s) :
    (Finset.univ.filter (fun w ↦ Function.update σ v s' w = s)).card =
      (Finset.univ.filter (fun w ↦ σ w = s)).card := by
  congr 1; ext w; by_cases hwv : w = v <;> simp [hwv, hvs, hne]

/-- Infecting a susceptible vertex increases `sisrInfectedCount` by `1`. -/
theorem sisrInfectedCount_update_I_of_S {σ : V → SISRState} {v : V} (hv : σ v = .S) :
    sisrInfectedCount (Function.update σ v .I) = sisrInfectedCount σ + 1 := by
  rw [sisrInfectedCount_def, sisrInfectedCount_def]
  exact card_filter_update_eq_add_one σ v .I (by rw [hv]; decide)

/-- Infecting a susceptible vertex decreases `sisrSusceptibleCount` by `1`. -/
theorem sisrSusceptibleCount_update_I_of_S {σ : V → SISRState} {v : V} (hv : σ v = .S) :
    sisrSusceptibleCount (Function.update σ v .I) + 1 = sisrSusceptibleCount σ := by
  rw [sisrSusceptibleCount_def, sisrSusceptibleCount_def]
  exact card_filter_update_eq_sub_one σ v .S .I hv (by decide)

/-- Infecting a susceptible vertex leaves `sisrDeactivatedCount` unchanged. -/
theorem sisrDeactivatedCount_update_I_of_S {σ : V → SISRState} {v : V} (hv : σ v = .S) :
    sisrDeactivatedCount (Function.update σ v .I) = sisrDeactivatedCount σ := by
  rw [sisrDeactivatedCount_def, sisrDeactivatedCount_def]
  exact card_filter_update_eq_of_ne σ v .D .I (by rw [hv]; decide) (by decide)

/-- Recovering an infected vertex decreases `sisrInfectedCount` by `1`. -/
theorem sisrInfectedCount_update_S_of_I {σ : V → SISRState} {v : V} (hv : σ v = .I) :
    sisrInfectedCount (Function.update σ v .S) + 1 = sisrInfectedCount σ := by
  rw [sisrInfectedCount_def, sisrInfectedCount_def]
  exact card_filter_update_eq_sub_one σ v .I .S hv (by decide)

/-- Recovering an infected vertex increases `sisrSusceptibleCount` by `1`. -/
theorem sisrSusceptibleCount_update_S_of_I {σ : V → SISRState} {v : V} (hv : σ v = .I) :
    sisrSusceptibleCount (Function.update σ v .S) = sisrSusceptibleCount σ + 1 := by
  rw [sisrSusceptibleCount_def, sisrSusceptibleCount_def]
  exact card_filter_update_eq_add_one σ v .S (by rw [hv]; decide)

/-- Recovering an infected vertex leaves `sisrDeactivatedCount` unchanged. -/
theorem sisrDeactivatedCount_update_S_of_I {σ : V → SISRState} {v : V} (hv : σ v = .I) :
    sisrDeactivatedCount (Function.update σ v .S) = sisrDeactivatedCount σ := by
  rw [sisrDeactivatedCount_def, sisrDeactivatedCount_def]
  exact card_filter_update_eq_of_ne σ v .D .S (by rw [hv]; decide) (by decide)

/-- Deactivating an infected vertex decreases `sisrInfectedCount` by `1`. -/
theorem sisrInfectedCount_update_D_of_I {σ : V → SISRState} {v : V} (hv : σ v = .I) :
    sisrInfectedCount (Function.update σ v .D) + 1 = sisrInfectedCount σ := by
  rw [sisrInfectedCount_def, sisrInfectedCount_def]
  exact card_filter_update_eq_sub_one σ v .I .D hv (by decide)

/-- Deactivating an infected vertex leaves `sisrSusceptibleCount` unchanged. -/
theorem sisrSusceptibleCount_update_D_of_I {σ : V → SISRState} {v : V} (hv : σ v = .I) :
    sisrSusceptibleCount (Function.update σ v .D) = sisrSusceptibleCount σ := by
  rw [sisrSusceptibleCount_def, sisrSusceptibleCount_def]
  exact card_filter_update_eq_of_ne σ v .S .D (by rw [hv]; decide) (by decide)

/-- Deactivating an infected vertex increases `sisrDeactivatedCount` by `1`. -/
theorem sisrDeactivatedCount_update_D_of_I {σ : V → SISRState} {v : V} (hv : σ v = .I) :
    sisrDeactivatedCount (Function.update σ v .D) = sisrDeactivatedCount σ + 1 := by
  rw [sisrDeactivatedCount_def, sisrDeactivatedCount_def]
  exact card_filter_update_eq_add_one σ v .D (by rw [hv]; decide)

end UpdateCounts

/-! ### 2. Off-diagonal SISR transition rate kernel -/

/-- Zero infected vertices inside hyperedge `h` if every member of `h` is not in state `I`. -/
theorem sisrInfectedInEdge_eq_zero_of_forall_ne {V : Type*} {σ : V → SISRState} {h : Set V}
    (hno : ∀ u ∈ h, σ u ≠ .I) : sisrInfectedInEdge σ h = 0 := by
  have hempty : {v : V | v ∈ h ∧ σ v = .I} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hu, huI⟩ ↦ hno u hu huI
  rw [sisrInfectedInEdge_def, hempty, Set.ncard_empty]

section RateKernel

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_ite_fiber {P : (V → SISRState) → ℕ} {k : ℤ} (x₀ : V → SISRState)
    (hx₀ : (P x₀ : ℤ) = k) (c : ℝ) :
    (∑ x : {σ : V → SISRState // (P σ : ℤ) = k}, if x.1 = x₀ then c else 0) = c := by
  let y₀ : {σ : V → SISRState // (P σ : ℤ) = k} := ⟨x₀, hx₀⟩
  have hite : ∀ x : {σ : V → SISRState // (P σ : ℤ) = k},
      (if x.1 = x₀ then c else 0) = if x = y₀ then c else 0 := fun x ↦ by
    by_cases hx : x = y₀
    · subst hx; simp [y₀]
    · have hne : x.1 ≠ x₀ := fun h ↦ hx (Subtype.ext h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
  rw [Finset.sum_congr rfl fun x _ ↦ hite x]; simp

/-- Off-diagonal transition rate kernel for the exact hypergraph SISR model: single-node
infection `S → I` at rate `sisrNodeInfectionRate H f τ σ v`, recovery `I → S` at rate `γ`,
and deactivation `I → D` at rate `β`. -/
noncomputable def sisrRate (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (σ σ' : V → SISRState) : ℝ :=
  ∑ v : V,
    if σ v = .S ∧ σ' = Function.update σ v .I then sisrNodeInfectionRate H f τ σ v
    else if σ v = .I ∧ σ' = Function.update σ v .S then γ
    else if σ v = .I ∧ σ' = Function.update σ v .D then β
    else 0

/-- Definitional expansion of `sisrRate`. -/
theorem sisrRate_def (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (σ σ' : V → SISRState) :
    sisrRate H f τ γ β σ σ' =
      ∑ v : V,
        if σ v = .S ∧ σ' = Function.update σ v .I then sisrNodeInfectionRate H f τ σ v
        else if σ v = .I ∧ σ' = Function.update σ v .S then γ
        else if σ v = .I ∧ σ' = Function.update σ v .D then β
        else 0 := (rfl)

/-- Diagonal self-transition rate vanishes identically for `sisrRate`. -/
@[simp]
theorem sisrRate_self (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (σ : V → SISRState) :
    sisrRate H f τ γ β σ σ = 0 := by
  rw [sisrRate_def]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  cases hv : σ v <;> simp [hv]

private theorem sisrRate_update (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    {σ : V → SISRState} {v : V} {a : SISRState} (hne : σ v ≠ a) :
    sisrRate H f τ γ β σ (Function.update σ v a) =
      if σ v = .S ∧ a = .I then sisrNodeInfectionRate H f τ σ v
      else if σ v = .I ∧ a = .S then γ
      else if σ v = .I ∧ a = .D then β else 0 := by
  have hinj : ∀ b, Function.update σ v a = Function.update σ v b ↔ a = b := fun b ↦
    ⟨fun h ↦ by simpa using congrFun h v, fun h ↦ by subst h; rfl⟩
  rw [sisrRate_def, Finset.sum_eq_single v]
  · simp [hinj]
  · intro w _ hwv
    have hne_upd : ∀ {b c : SISRState}, b ≠ c → σ w = b →
        Function.update σ v a ≠ Function.update σ w c := fun hbc hw heq ↦
      hwv ((update_eq_update_iff_of_ne hne (by rw [hw]; exact hbc)).mp heq).1.symm
    split_ifs with h1 h2 h3
    · exact absurd h1.2 (hne_upd (by decide) h1.1)
    · exact absurd h2.2 (hne_upd (by decide) h2.1)
    · exact absurd h3.2 (hne_upd (by decide) h3.1)
    · rfl
  · intro hv_mem; exact absurd (Finset.mem_univ v) hv_mem

/-- Rate of infecting a single susceptible node `v` from state `σ`. -/
theorem sisrRate_update_I_of_S (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    {σ : V → SISRState} {v : V} (hv : σ v = .S) :
    sisrRate H f τ γ β σ (Function.update σ v .I) = sisrNodeInfectionRate H f τ σ v := by
  rw [sisrRate_update H f τ γ β (by rw [hv]; decide)]; simp [hv]

/-- Rate of recovering a single infected node `v` from state `σ`. -/
theorem sisrRate_update_S_of_I (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    {σ : V → SISRState} {v : V} (hv : σ v = .I) :
    sisrRate H f τ γ β σ (Function.update σ v .S) = γ := by
  rw [sisrRate_update H f τ γ β (by rw [hv]; decide)]; simp [hv]

/-- Rate of deactivating a single infected node `v` from state `σ`. -/
theorem sisrRate_update_D_of_I (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    {σ : V → SISRState} {v : V} (hv : σ v = .I) :
    sisrRate H f τ γ β σ (Function.update σ v .D) = β := by
  rw [sisrRate_update H f τ γ β (by rw [hv]; decide)]; simp [hv]

/-- Nonzero `sisrRate σ σ'` forces an explicit single-vertex infection, recovery, or deactivation
transition from `σ` to `σ'`. -/
theorem exists_transition_of_sisrRate_ne_zero {H : Hypergraph V} {f : ℤ → ℝ} {τ γ β : ℝ}
    {σ σ' : V → SISRState} (h : sisrRate H f τ γ β σ σ' ≠ 0) :
    ∃ v : V,
      (σ v = .S ∧ σ' = Function.update σ v .I) ∨
      (σ v = .I ∧ σ' = Function.update σ v .S) ∨
      (σ v = .I ∧ σ' = Function.update σ v .D) := by
  by_contra hnone; push Not at hnone; apply h; rw [sisrRate_def]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rcases hnone v with ⟨h1, h2, h3⟩
  split_ifs with c1 c2 c3
  · exact absurd c1.2 (h1 c1.1)
  · exact absurd c2.2 (h2 c2.1)
  · exact absurd c3.2 (h3 c3.1)
  · rfl

/-- Nonzero `sisrRate σ σ'` shifts `sisrInfectedCount` by `±1`. -/
theorem sisrInfectedCount_diff_of_sisrRate_ne_zero {H : Hypergraph V} {f : ℤ → ℝ} {τ γ β : ℝ}
    {σ σ' : V → SISRState} (h : sisrRate H f τ γ β σ σ' ≠ 0) :
    (sisrInfectedCount σ' : ℤ) = (sisrInfectedCount σ : ℤ) + 1 ∨
      (sisrInfectedCount σ' : ℤ) = (sisrInfectedCount σ : ℤ) - 1 := by
  rcases exists_transition_of_sisrRate_ne_zero h with ⟨v, ⟨hv, rfl⟩ | ⟨hv, rfl⟩ | ⟨hv, rfl⟩⟩
  · left; exact_mod_cast sisrInfectedCount_update_I_of_S hv
  · right; have := sisrInfectedCount_update_S_of_I hv; omega
  · right; have := sisrInfectedCount_update_D_of_I hv; omega

/-- Nonzero `sisrRate σ σ'` changes `sisrSusceptibleCount` by `+1`, `0` (deactivation), or
`-1`. -/
theorem sisrSusceptibleCount_diff_of_sisrRate_ne_zero {H : Hypergraph V} {f : ℤ → ℝ} {τ γ β : ℝ}
    {σ σ' : V → SISRState} (h : sisrRate H f τ γ β σ σ' ≠ 0) :
    (sisrSusceptibleCount σ' : ℤ) = (sisrSusceptibleCount σ : ℤ) + 1 ∨
      (sisrSusceptibleCount σ' : ℤ) = (sisrSusceptibleCount σ : ℤ) ∨
      (sisrSusceptibleCount σ' : ℤ) = (sisrSusceptibleCount σ : ℤ) - 1 := by
  rcases exists_transition_of_sisrRate_ne_zero h with ⟨v, ⟨hv, rfl⟩ | ⟨hv, rfl⟩ | ⟨hv, rfl⟩⟩
  · right; right; have := sisrSusceptibleCount_update_I_of_S hv; omega
  · left; exact_mod_cast sisrSusceptibleCount_update_S_of_I hv
  · right; left; exact_mod_cast sisrSusceptibleCount_update_D_of_I hv

/-- Every entry of `sisrRate` is nonnegative when `τ, γ, β ≥ 0` and `f ≥ 0` on `ℕ`. -/
theorem sisrRate_nonneg (H : Hypergraph V) {f : ℤ → ℝ} {τ γ β : ℝ}
    (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hf : ∀ n : ℕ, 0 ≤ f (n : ℤ))
    (σ σ' : V → SISRState) : 0 ≤ sisrRate H f τ γ β σ σ' := by
  rw [sisrRate_def]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs
  · rw [sisrNodeInfectionRate_def]
    exact mul_nonneg hτ (Finset.sum_nonneg fun h _ ↦ hf _)
  · exact hγ
  · exact hβ
  · exact le_rfl

/-- Under nonnegative parameters and weight function, `sisrRate` satisfies `HasNonnegOffDiag`. -/
theorem hasNonnegOffDiag_sisrRate (H : Hypergraph V) {f : ℤ → ℝ} {τ γ β : ℝ}
    (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hf : ∀ n : ℕ, 0 ≤ f (n : ℤ)) :
    ProbabilityTheory.HasNonnegOffDiag (sisrRate H f τ γ β) :=
  ProbabilityTheory.hasNonnegOffDiag_of_nonneg (sisrRate_nonneg H hτ hγ hβ hf)

omit [DecidableEq V] in
/-- Per-node infection rate vanishes when `f 0 = 0` and no incident hyperedge contains an
infected vertex. -/
theorem sisrNodeInfectionRate_eq_zero_of_no_infected_neighbor (H : Hypergraph V) {f : ℤ → ℝ}
    (hf0 : f 0 = 0) (τ : ℝ) {σ : V → SISRState} {v : V}
    (hno : ∀ h ∈ E(H), v ∈ h → ∀ u ∈ h, σ u ≠ .I) :
    sisrNodeInfectionRate H f τ σ v = 0 := by
  rw [sisrNodeInfectionRate_def, mul_eq_zero]; right
  refine Finset.sum_eq_zero fun h hh ↦ ?_
  obtain ⟨hhE, hvh⟩ := mem_incEdgeFinset.mp hh
  rw [sisrInfectedInEdge_eq_zero_of_forall_ne (hno h hhE hvh), Int.ofNat_zero, hf0]

/-- An infection transition rate vanishes when `f 0 = 0` and the target vertex has no infected
hyperedge neighbors. -/
theorem sisrRate_eq_zero_of_no_infected_neighbor (H : Hypergraph V) {f : ℤ → ℝ}
    (hf0 : f 0 = 0) (τ γ β : ℝ) {σ σ' : V → SISRState} {v : V} (hv : σ v = .S)
    (hσ' : σ' = Function.update σ v .I) (hno : ∀ h ∈ E(H), v ∈ h → ∀ u ∈ h, σ u ≠ .I) :
    sisrRate H f τ γ β σ σ' = 0 := by
  rw [hσ', sisrRate_update_I_of_S H f τ γ β hv]
  exact sisrNodeInfectionRate_eq_zero_of_no_infected_neighbor H hf0 τ hno

/-- All outgoing transition rates vanish from any disease-free configuration (`N_I(σ) = 0`)
when `f 0 = 0`. -/
theorem sisrRate_eq_zero_of_infectedCount_zero (H : Hypergraph V) {f : ℤ → ℝ}
    (hf0 : f 0 = 0) (τ γ β : ℝ) {σ : V → SISRState} (h0 : sisrInfectedCount σ = 0)
    (σ' : V → SISRState) : sisrRate H f τ γ β σ σ' = 0 := by
  rw [sisrRate_def]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hvI : σ v ≠ .I := fun hI ↦ by
    rw [sisrInfectedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ v) hI
  split_ifs with h1 h2 h3
  · rw [sisrNodeInfectionRate_def, Finset.sum_eq_zero fun h _ ↦ by
      rw [sisrInfectedInEdge_eq_zero_of_count_zero h0 h, Int.ofNat_zero, hf0], mul_zero]
  · exact absurd h2.1 hvI
  · exact absurd h3.1 hvI
  · rfl

/-- Total outgoing jump rate from configuration `σ` equals
`τ * sisrTotalSI H f σ + (γ + β) * sisrInfectedCount σ`. -/
theorem sum_sisrRate_eq (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (σ : V → SISRState) :
    ∑ σ' : V → SISRState, sisrRate H f τ γ β σ σ' =
      τ * sisrTotalSI H f σ + (γ + β) * (sisrInfectedCount σ : ℝ) := by
  simp_rw [sisrRate_def]; rw [Finset.sum_comm]
  have hterm : ∀ v : V,
      (∑ σ' : V → SISRState,
        if σ v = .S ∧ σ' = Function.update σ v .I then sisrNodeInfectionRate H f τ σ v
        else if σ v = .I ∧ σ' = Function.update σ v .S then γ
        else if σ v = .I ∧ σ' = Function.update σ v .D then β else 0) =
      (if σ v = .S then sisrNodeInfectionRate H f τ σ v else 0) +
        (if σ v = .I then γ + β else 0) := fun v ↦ by
    cases hv : σ v
    · simp [Finset.sum_ite_eq']
    · have hne : Function.update σ v .S ≠ Function.update σ v .D := fun h ↦ by
        have := congrFun h v; simp at this
      have hI : ∀ σ' : V → SISRState,
          (if SISRState.I = .S ∧ σ' = Function.update σ v .I then
              sisrNodeInfectionRate H f τ σ v
            else if SISRState.I = .I ∧ σ' = Function.update σ v .S then γ
            else if SISRState.I = .I ∧ σ' = Function.update σ v .D then β else 0) =
          (if σ' = Function.update σ v .S then γ else 0) +
            (if σ' = Function.update σ v .D then β else 0) := fun σ' ↦ by
        by_cases hS : σ' = Function.update σ v .S <;> simp [hS, hne]
      rw [Finset.sum_congr rfl fun σ' _ ↦ hI σ', Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
    · simp
  simp only [hterm, Finset.sum_add_distrib, ← mul_sisrTotalSI_eq_sum_nodeRate]
  congr 1; simp [sisrInfectedCount_def, Finset.sum_ite]; ring

end RateKernel

/-! ### 3. Conservative CTMC generator and Kolmogorov forward matrix -/

section GeneratorAndForward

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Conservative continuous-time Markov jump generator `Q` of the exact hypergraph SISR model. -/
noncomputable def sisrGenerator (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) :
    Matrix (V → SISRState) (V → SISRState) ℝ :=
  ProbabilityTheory.jumpRateMatrix (sisrRate H f τ γ β)

/-- Definitional expansion of `sisrGenerator`. -/
theorem sisrGenerator_def (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) :
    sisrGenerator H f τ γ β = ProbabilityTheory.jumpRateMatrix (sisrRate H f τ γ β) := (rfl)

/-- Off-diagonal entries of `sisrGenerator` coincide with `sisrRate`. -/
theorem sisrGenerator_of_ne (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    {σ σ' : V → SISRState} (hne : σ ≠ σ') :
    sisrGenerator H f τ γ β σ σ' = sisrRate H f τ γ β σ σ' :=
  ProbabilityTheory.jumpRateMatrix_of_ne (sisrRate H f τ γ β) hne

/-- Diagonal entry of `sisrGenerator` equals the negated total exit rate from `σ`. -/
theorem sisrGenerator_diag (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (σ : V → SISRState) :
    sisrGenerator H f τ γ β σ σ =
      -τ * sisrTotalSI H f σ - (γ + β) * (sisrInfectedCount σ : ℝ) := by
  rw [sisrGenerator_def, ProbabilityTheory.jumpRateMatrix_diag]
  have hsum : ∑ σ' ∈ Finset.univ.erase σ, sisrRate H f τ γ β σ σ' =
      ∑ σ' : V → SISRState, sisrRate H f τ γ β σ σ' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ), sisrRate_self, zero_add]
  rw [hsum, sum_sisrRate_eq]; ring

/-- `sisrGenerator` is a genuine Markov generator whenever `τ, γ, β ≥ 0` and `f ≥ 0` on `ℕ`. -/
theorem sisrGenerator_isMarkovGenerator (H : Hypergraph V) {f : ℤ → ℝ} {τ γ β : ℝ}
    (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hf : ∀ n : ℕ, 0 ≤ f (n : ℤ)) :
    (sisrGenerator H f τ γ β).IsMarkovGenerator :=
  (Matrix.isMarkovGenerator_jumpRateMatrix_iff (sisrRate H f τ γ β)).mpr
    (hasNonnegOffDiag_sisrRate H hτ hγ hβ hf)

/-- Forward Kolmogorov matrix `Qᵀ` governing the master equation `dp/dt = Qᵀ *ᵥ p`. -/
noncomputable def sisrForwardMatrix (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) :
    Matrix (V → SISRState) (V → SISRState) ℝ :=
  (sisrGenerator H f τ γ β)ᵀ

/-- Definitional expansion of `sisrForwardMatrix`. -/
theorem sisrForwardMatrix_def (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) :
    sisrForwardMatrix H f τ γ β = (sisrGenerator H f τ γ β)ᵀ := (rfl)

/-- Entrywise evaluation of `sisrForwardMatrix` swaps source and target configurations. -/
@[simp]
theorem sisrForwardMatrix_apply (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (σ' σ : V → SISRState) :
    sisrForwardMatrix H f τ γ β σ' σ = sisrGenerator H f τ γ β σ σ' := (rfl)

/-- Off-diagonal entries of `sisrForwardMatrix` equal `sisrRate` from column `σ` to row `σ'`. -/
theorem sisrForwardMatrix_of_ne (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    {σ' σ : V → SISRState} (hne : σ' ≠ σ) :
    sisrForwardMatrix H f τ γ β σ' σ = sisrRate H f τ γ β σ σ' :=
  sisrGenerator_of_ne H f τ γ β hne.symm

/-- Exact diagonal formula for `sisrForwardMatrix`. -/
theorem sisrForwardMatrix_diag (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (σ : V → SISRState) :
    sisrForwardMatrix H f τ γ β σ σ =
      -τ * sisrTotalSI H f σ - (γ + β) * (sisrInfectedCount σ : ℝ) :=
  sisrGenerator_diag H f τ γ β σ

/-- Every column of `sisrForwardMatrix` sums to zero. -/
theorem sum_col_sisrForwardMatrix_eq_zero (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (σ : V → SISRState) :
    ∑ σ' : V → SISRState, sisrForwardMatrix H f τ γ β σ' σ = 0 := by
  simp only [sisrForwardMatrix_apply, sisrGenerator_def]
  exact ProbabilityTheory.sum_jumpRateMatrix_row (sisrRate H f τ γ β) σ

end GeneratorAndForward

/-! ### 4. Block decomposition on the infected-count classes `S^k` -/

section ClassIBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_Icc_class_eq_three {P : (V → SISRState) → ℕ}
    (hP : ∀ σ, P σ ≤ Fintype.card V) (k : ℤ)
    (g : ∀ m : ℤ, {σ : V → SISRState // (P σ : ℤ) = m} → ℝ)
    (hzero : ∀ m, m ≠ k - 1 → m ≠ k → m ≠ k + 1 → ∀ j, g m j = 0) :
    (∑ m ∈ Finset.Icc (0 : ℤ) (Fintype.card V), ∑ j : {σ // (P σ : ℤ) = m}, g m j) =
      (∑ j, g (k - 1) j) + (∑ j, g k j) + (∑ j, g (k + 1) j) := by
  let S : Finset ℤ := Finset.Icc (0 : ℤ) (Fintype.card V)
  let T : Finset ℤ := {k - 1, k, k + 1}
  have hS_sub : ∑ m ∈ S, (∑ j, g m j) = ∑ m ∈ S ∪ T, (∑ j, g m j) := by
    refine Finset.sum_subset Finset.subset_union_left fun m _ hmS ↦ ?_
    have : IsEmpty {σ : V → SISRState // (P σ : ℤ) = m} := ⟨fun σ ↦ by
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hmS
      have := σ.2; have := hP σ.1; omega⟩
    simp
  have hT_sub : ∑ m ∈ T, (∑ j, g m j) = ∑ m ∈ S ∪ T, (∑ j, g m j) := by
    refine Finset.sum_subset Finset.subset_union_right fun m _ hmT ↦ ?_
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hmT
    exact Finset.sum_eq_zero fun j _ ↦ hzero m hmT.1 hmT.2.1 hmT.2.2 j
  change ∑ m ∈ S, (∑ j, g m j) = _
  rw [hS_sub, ← hT_sub]
  simp only [T, Finset.sum_insert (by simp; omega : k - 1 ∉ ({k, k + 1} : Finset ℤ)),
    Finset.sum_insert (by simp : k ∉ ({k + 1} : Finset ℤ)), Finset.sum_singleton]; ring

/-- Sub-diagonal infection block `A_1^k` mapping `S^{k-1}` to `S^k`. -/
noncomputable def sisrBlockA1 (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ) :
    Matrix (SISRClassI V k) (SISRClassI V (k - 1)) ℝ :=
  fun i j ↦ ∑ v : V,
    if j.1 v = .S ∧ i.1 = Function.update j.1 v .I then sisrNodeInfectionRate H f τ j.1 v else 0

/-- Definitional expansion of `sisrBlockA1`. -/
theorem sisrBlockA1_def (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ) :
    sisrBlockA1 H f τ k = fun i j ↦ ∑ v : V,
      if j.1 v = .S ∧ i.1 = Function.update j.1 v .I then
        sisrNodeInfectionRate H f τ j.1 v else 0 := (rfl)

/-- Entrywise evaluation of `sisrBlockA1`. -/
@[simp]
theorem sisrBlockA1_apply (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ)
    (i : SISRClassI V k) (j : SISRClassI V (k - 1)) :
    sisrBlockA1 H f τ k i j = ∑ v : V,
      if j.1 v = .S ∧ i.1 = Function.update j.1 v .I then
        sisrNodeInfectionRate H f τ j.1 v else 0 := (rfl)

omit [DecidableEq V] in
/-- Diagonal exit-rate block `B_1^k` mapping `S^k` to `S^k`. -/
noncomputable def sisrBlockB1 (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ) :
    Matrix (SISRClassI V k) (SISRClassI V k) ℝ :=
  fun i j ↦ if i = j then -τ * sisrTotalSI H f j.1 - (γ + β) * (k : ℝ) else 0

omit [DecidableEq V] in
/-- Definitional expansion of `sisrBlockB1`. -/
theorem sisrBlockB1_def (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ) :
    sisrBlockB1 H f τ γ β k = fun i j ↦
      if i = j then -τ * sisrTotalSI H f j.1 - (γ + β) * (k : ℝ) else 0 := (rfl)

omit [DecidableEq V] in
/-- Entrywise evaluation of `sisrBlockB1`. -/
@[simp]
theorem sisrBlockB1_apply (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ)
    (i j : SISRClassI V k) :
    sisrBlockB1 H f τ γ β k i j =
      if i = j then -τ * sisrTotalSI H f j.1 - (γ + β) * (k : ℝ) else 0 := (rfl)

/-- Super-diagonal recovery and deactivation block `C_1^k` mapping `S^{k+1}` to `S^k`. -/
def sisrBlockC1 (γ β : ℝ) (k : ℤ) : Matrix (SISRClassI V k) (SISRClassI V (k + 1)) ℝ :=
  fun i j ↦ ∑ v : V,
    if j.1 v = .I ∧ i.1 = Function.update j.1 v .S then γ
    else if j.1 v = .I ∧ i.1 = Function.update j.1 v .D then β else 0

/-- Definitional expansion of `sisrBlockC1`. -/
theorem sisrBlockC1_def (γ β : ℝ) (k : ℤ) :
    sisrBlockC1 (V := V) γ β k = fun i j ↦ ∑ v : V,
      if j.1 v = .I ∧ i.1 = Function.update j.1 v .S then γ
      else if j.1 v = .I ∧ i.1 = Function.update j.1 v .D then β else 0 := (rfl)

/-- Entrywise evaluation of `sisrBlockC1`. -/
@[simp]
theorem sisrBlockC1_apply (γ β : ℝ) (k : ℤ)
    (i : SISRClassI V k) (j : SISRClassI V (k + 1)) :
    sisrBlockC1 γ β k i j = ∑ v : V,
      if j.1 v = .I ∧ i.1 = Function.update j.1 v .S then γ
      else if j.1 v = .I ∧ i.1 = Function.update j.1 v .D then β else 0 := (rfl)

/-- Extracting the `S^{k-1} → S^k` block of `sisrForwardMatrix` recovers `sisrBlockA1`. -/
theorem sisrForwardMatrix_classI_pred_eq_sisrBlockA1 (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ β : ℝ) (k : ℤ) (i : SISRClassI V k) (j : SISRClassI V (k - 1)) :
    sisrForwardMatrix H f τ γ β i.1 j.1 = sisrBlockA1 H f τ k i j := by
  have hne : i.1 ≠ j.1 := fun h ↦ by have hi := i.2; have hj := j.2; rw [h] at hi; omega
  rw [sisrForwardMatrix_of_ne H f τ γ β hne, sisrRate_def, sisrBlockA1_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h1 : j.1 v = .S ∧ i.1 = Function.update j.1 v .I
  · simp [h1]
  · have h2 : ¬ (j.1 v = .I ∧ i.1 = Function.update j.1 v .S) := fun ⟨hv, heq⟩ ↦ by
      have := sisrInfectedCount_update_S_of_I hv
      rw [← heq] at this; have hi := i.2; have hj := j.2; omega
    have h3 : ¬ (j.1 v = .I ∧ i.1 = Function.update j.1 v .D) := fun ⟨hv, heq⟩ ↦ by
      have := sisrInfectedCount_update_D_of_I hv
      rw [← heq] at this; have hi := i.2; have hj := j.2; omega
    simp [h1, h2, h3]

/-- Extracting the `S^k → S^k` block of `sisrForwardMatrix` recovers the diagonal matrix
`sisrBlockB1`. -/
theorem sisrForwardMatrix_classI_same_eq_sisrBlockB1 (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ β : ℝ) (k : ℤ) (i j : SISRClassI V k) :
    sisrForwardMatrix H f τ γ β i.1 j.1 = sisrBlockB1 H f τ γ β k i j := by
  by_cases hij : i = j
  · subst hij
    rw [sisrForwardMatrix_diag, sisrBlockB1_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hk : (sisrInfectedCount i.1 : ℝ) = (k : ℝ) := by exact_mod_cast i.2
    rw [hk]
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    rw [sisrForwardMatrix_of_ne H f τ γ β hne, sisrBlockB1_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    by_contra hrate
    rcases sisrInfectedCount_diff_of_sisrRate_ne_zero hrate with hdiff | hdiff <;>
      [have hi := i.2; have hi := i.2] <;> have hj := j.2 <;> omega

/-- Extracting the `S^{k+1} → S^k` block of `sisrForwardMatrix` recovers `sisrBlockC1`. -/
theorem sisrForwardMatrix_classI_succ_eq_sisrBlockC1 (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ β : ℝ) (k : ℤ) (i : SISRClassI V k) (j : SISRClassI V (k + 1)) :
    sisrForwardMatrix H f τ γ β i.1 j.1 = sisrBlockC1 γ β k i j := by
  have hne : i.1 ≠ j.1 := fun h ↦ by have hi := i.2; have hj := j.2; rw [h] at hi; omega
  rw [sisrForwardMatrix_of_ne H f τ γ β hne, sisrRate_def, sisrBlockC1_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 : ¬ (j.1 v = .S ∧ i.1 = Function.update j.1 v .I) := fun ⟨hv, heq⟩ ↦ by
    have := sisrInfectedCount_update_I_of_S hv
    rw [← heq] at this; have hi := i.2; have hj := j.2; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]

/-- Entries of `sisrForwardMatrix` between `S^m` and `S^k` vanish whenever `|m - k| > 1`. -/
theorem sisrForwardMatrix_classI_eq_zero_of_ne (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ β : ℝ) {k m : ℤ} (hm1 : m ≠ k - 1) (hm0 : m ≠ k) (hm2 : m ≠ k + 1)
    (i : SISRClassI V k) (j : SISRClassI V m) :
    sisrForwardMatrix H f τ γ β i.1 j.1 = 0 := by
  have hne : i.1 ≠ j.1 := fun h ↦ hm0 (by have hi := i.2; have hj := j.2; rw [h] at hi; omega)
  rw [sisrForwardMatrix_of_ne H f τ γ β hne]
  by_contra hrate
  rcases sisrInfectedCount_diff_of_sisrRate_ne_zero hrate with hdiff | hdiff <;>
    have hi := i.2 <;> have hj := j.2 <;> [exact hm1 (by omega); exact hm2 (by omega)]

/-- Column sum `(e_{k+1} A_1^{k+1})_j = τ * sisrTotalSI H f j` for `j ∈ S^k`. -/
theorem sum_col_sisrBlockA1_succ (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ)
    (j : SISRClassI V k) :
    ∑ i : SISRClassI V (k + 1),
      sisrBlockA1 H f τ (k + 1) i ⟨j.1, by rw [add_sub_cancel_right]; exact j.2⟩ =
        τ * sisrTotalSI H f j.1 := by
  simp only [sisrBlockA1_apply]
  rw [Finset.sum_comm, mul_sisrTotalSI_eq_sum_nodeRate]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : j.1 v = .S
  · have hcnt : (sisrInfectedCount (Function.update j.1 v .I) : ℤ) = k + 1 := by
      have := sisrInfectedCount_update_I_of_S hv; have hj := j.2; omega
    simp_rw [hv, true_and]
    exact sum_ite_fiber (Function.update j.1 v .I) hcnt (sisrNodeInfectionRate H f τ j.1 v)
  · simp [hv]

/-- Column sum `(e_{k-1} C_1^{k-1})_j = k * (γ + β)` for `j ∈ S^k`. -/
theorem sum_col_sisrBlockC1_pred (γ β : ℝ) (k : ℤ) (j : SISRClassI V k) :
    ∑ i : SISRClassI V (k - 1),
      sisrBlockC1 γ β (k - 1) i ⟨j.1, by rw [sub_add_cancel]; exact j.2⟩ =
        (k : ℝ) * (γ + β) := by
  simp only [sisrBlockC1_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ v : V,
      (∑ i : SISRClassI V (k - 1),
        if j.1 v = .I ∧ i.1 = Function.update j.1 v .S then γ
        else if j.1 v = .I ∧ i.1 = Function.update j.1 v .D then β else 0) =
      if j.1 v = .I then γ + β else 0 := fun v ↦ by
    by_cases hv : j.1 v = .I
    · have hcS : (sisrInfectedCount (Function.update j.1 v .S) : ℤ) = k - 1 := by
        have := sisrInfectedCount_update_S_of_I hv; have hj := j.2; omega
      have hcD : (sisrInfectedCount (Function.update j.1 v .D) : ℤ) = k - 1 := by
        have := sisrInfectedCount_update_D_of_I hv; have hj := j.2; omega
      have hne : Function.update j.1 v .S ≠ Function.update j.1 v .D := fun h ↦ by
        have := congrFun h v; simp at this
      have hsplit : ∀ i : SISRClassI V (k - 1),
          (if j.1 v = .I ∧ i.1 = Function.update j.1 v .S then γ
            else if j.1 v = .I ∧ i.1 = Function.update j.1 v .D then β else 0) =
          (if i.1 = Function.update j.1 v .S then γ else 0) +
            (if i.1 = Function.update j.1 v .D then β else 0) := fun i ↦ by
        by_cases hS : i.1 = Function.update j.1 v .S <;> simp [hv, hS, hne]
      rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib,
        sum_ite_fiber (Function.update j.1 v .S) hcS γ,
        sum_ite_fiber (Function.update j.1 v .D) hcD β]
      simp [hv]
    · simp [hv]
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v]
  have hk : (sisrInfectedCount j.1 : ℝ) = (k : ℝ) := by exact_mod_cast j.2
  rw [sisrInfectedCount_def] at hk
  simp [Finset.sum_ite, hk]; ring

/-- Column sum `(e_k B_1^k)_j = -τ * sisrTotalSI H f j - k * (γ + β)` for `j ∈ S^k`. -/
theorem sum_col_sisrBlockB1 (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ)
    (j : SISRClassI V k) :
    ∑ i : SISRClassI V k, sisrBlockB1 H f τ γ β k i j =
      -τ * sisrTotalSI H f j.1 - (k : ℝ) * (γ + β) := by
  simp [sisrBlockB1_apply, Finset.sum_ite_eq']; ring

/-- Column-sum cancellation across the `S^k` block decomposition:
`(e_{k+1} A_1^{k+1})_j + (e_k B_1^k)_j + (e_{k-1} C_1^{k-1})_j = 0`. -/
theorem sum_col_sisrBlockABC_eq_zero (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ)
    (j : SISRClassI V k) :
    (∑ i : SISRClassI V (k + 1),
        sisrBlockA1 H f τ (k + 1) i ⟨j.1, by rw [add_sub_cancel_right]; exact j.2⟩) +
      (∑ i : SISRClassI V k, sisrBlockB1 H f τ γ β k i j) +
      (∑ i : SISRClassI V (k - 1),
        sisrBlockC1 γ β (k - 1) i ⟨j.1, by rw [sub_add_cancel]; exact j.2⟩) = 0 := by
  rw [sum_col_sisrBlockA1_succ, sum_col_sisrBlockB1, sum_col_sisrBlockC1_pred]; ring

omit [DecidableEq V] in
/-- Restriction of a state-space vector `X` to the `k`-infected class `S^k`. -/
def sisrClassIVec (X : (V → SISRState) → ℝ) (k : ℤ) : SISRClassI V k → ℝ :=
  fun i ↦ X i.1

omit [DecidableEq V] in
/-- Definitional expansion of `sisrClassIVec`. -/
theorem sisrClassIVec_def (X : (V → SISRState) → ℝ) (k : ℤ) :
    sisrClassIVec X k = fun i ↦ X i.1 := (rfl)

omit [DecidableEq V] in
/-- Pointwise evaluation of `sisrClassIVec`. -/
@[simp]
theorem sisrClassIVec_apply (X : (V → SISRState) → ℝ) (k : ℤ) (i : SISRClassI V k) :
    sisrClassIVec X k i = X i.1 := (rfl)

/-- Action of `sisrForwardMatrix` on `X` restricted to `S^k` equals
`A_1^k X^{k-1} + B_1^k X^k + C_1^k X^{k+1}`. -/
theorem sisrForwardMatrix_mulVec_classI (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (x : (V → SISRState) → ℝ) (k : ℤ) (i : SISRClassI V k) :
    (sisrForwardMatrix H f τ γ β *ᵥ x) i.1 =
      (sisrBlockA1 H f τ k *ᵥ sisrClassIVec x (k - 1) +
        sisrBlockB1 H f τ γ β k *ᵥ sisrClassIVec x k +
        sisrBlockC1 γ β k *ᵥ sisrClassIVec x (k + 1)) i := by
  rw [Matrix.mulVec, dotProduct, sum_sisr_eq_sum_classI]
  rw [sum_Icc_class_eq_three sisrInfectedCount_le_card k
    (fun m j ↦ sisrForwardMatrix H f τ γ β i.1 j.1 * x j.1)
    (fun m hm1 hm0 hm2 j ↦ by
      rw [sisrForwardMatrix_classI_eq_zero_of_ne H f τ γ β hm1 hm0 hm2 i j, zero_mul])]
  have hsum : ∀ (m : ℤ) (M : Matrix (SISRClassI V k) (SISRClassI V m) ℝ),
      (∀ j, sisrForwardMatrix H f τ γ β i.1 j.1 = M i j) →
      ∑ j : SISRClassI V m, sisrForwardMatrix H f τ γ β i.1 j.1 * x j.1 =
        (M *ᵥ sisrClassIVec x m) i := fun m M hM ↦ by
    simp only [Matrix.mulVec, dotProduct, sisrClassIVec_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hM j]
  rw [hsum _ _ (sisrForwardMatrix_classI_pred_eq_sisrBlockA1 H f τ γ β k i),
    hsum _ _ (sisrForwardMatrix_classI_same_eq_sisrBlockB1 H f τ γ β k i),
    hsum _ _ (sisrForwardMatrix_classI_succ_eq_sisrBlockC1 H f τ γ β k i)]; rfl

/-- Block forward ODE on the infected-count class `S^k`:
`dX^k/dt = A_1^k X^{k-1} + B_1^k X^k + C_1^k X^{k+1}`. -/
theorem hasDerivAt_sisrClassIVec_of_forwardODE (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    {X : ℝ → (V → SISRState) → ℝ} {t : ℝ}
    (hode : HasDerivAt X (sisrForwardMatrix H f τ γ β *ᵥ X t) t) (k : ℤ) :
    HasDerivAt (fun u ↦ sisrClassIVec (X u) k)
      (sisrBlockA1 H f τ k *ᵥ sisrClassIVec (X t) (k - 1) +
        sisrBlockB1 H f τ γ β k *ᵥ sisrClassIVec (X t) k +
        sisrBlockC1 γ β k *ᵥ sisrClassIVec (X t) (k + 1)) t :=
  hasDerivAt_pi.mpr fun i ↦ ((hasDerivAt_pi.mp hode) i.1).congr_deriv
    (sisrForwardMatrix_mulVec_classI H f τ γ β (X t) k i)

end ClassIBlocks

/-! ### 5. Block decomposition on the susceptible-count classes `R^k` -/

section ClassSBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sub-diagonal recovery block `M^k` mapping `R^{k-1}` to `R^k` (`I → S` at rate `γ`). -/
def sisrBlockM (γ : ℝ) (k : ℤ) : Matrix (SISRClassS V k) (SISRClassS V (k - 1)) ℝ :=
  fun i j ↦ ∑ v : V, if j.1 v = .I ∧ i.1 = Function.update j.1 v .S then γ else 0

/-- Definitional expansion of `sisrBlockM`. -/
theorem sisrBlockM_def (γ : ℝ) (k : ℤ) :
    sisrBlockM (V := V) γ k = fun i j ↦
      ∑ v : V, if j.1 v = .I ∧ i.1 = Function.update j.1 v .S then γ else 0 := (rfl)

/-- Entrywise evaluation of `sisrBlockM`. -/
@[simp]
theorem sisrBlockM_apply (γ : ℝ) (k : ℤ) (i : SISRClassS V k) (j : SISRClassS V (k - 1)) :
    sisrBlockM γ k i j =
      ∑ v : V, if j.1 v = .I ∧ i.1 = Function.update j.1 v .S then γ else 0 := (rfl)

/-- Same-class block `N^k` mapping `R^k` to `R^k`, combining the diagonal forward entries
with off-diagonal `I → D` deactivation transitions of rate `β`. -/
noncomputable def sisrBlockN (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ) :
    Matrix (SISRClassS V k) (SISRClassS V k) ℝ :=
  fun i j ↦
    if i = j then -τ * sisrTotalSI H f j.1 - (γ + β) * (sisrInfectedCount j.1 : ℝ)
    else ∑ v : V, if j.1 v = .I ∧ i.1 = Function.update j.1 v .D then β else 0

/-- Definitional expansion of `sisrBlockN`. -/
theorem sisrBlockN_def (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ) :
    sisrBlockN (V := V) H f τ γ β k = fun i j ↦
      if i = j then -τ * sisrTotalSI H f j.1 - (γ + β) * (sisrInfectedCount j.1 : ℝ)
      else ∑ v : V, if j.1 v = .I ∧ i.1 = Function.update j.1 v .D then β else 0 := (rfl)

/-- Entrywise evaluation of `sisrBlockN`. -/
@[simp]
theorem sisrBlockN_apply (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ)
    (i j : SISRClassS V k) :
    sisrBlockN H f τ γ β k i j =
      if i = j then -τ * sisrTotalSI H f j.1 - (γ + β) * (sisrInfectedCount j.1 : ℝ)
      else ∑ v : V, if j.1 v = .I ∧ i.1 = Function.update j.1 v .D then β else 0 := (rfl)

/-- Diagonal entry `N^k_{ii} = -τ N_{SI} - (γ + β) N_I`. -/
theorem sisrBlockN_diag (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ)
    (i : SISRClassS V k) :
    sisrBlockN H f τ γ β k i i =
      -τ * sisrTotalSI H f i.1 - (γ + β) * (sisrInfectedCount i.1 : ℝ) := by simp

/-- Diagonal entry of `sisrBlockN` agrees with the diagonal of `sisrForwardMatrix`. -/
theorem sisrBlockN_diag_eq_forwardMatrix (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ)
    (i : SISRClassS V k) :
    sisrBlockN H f τ γ β k i i = sisrForwardMatrix H f τ γ β i.1 i.1 := by
  rw [sisrBlockN_diag, sisrForwardMatrix_diag]

/-- Any deactivation `I → D` inside `R^k` produces an off-diagonal entry `β` in `sisrBlockN`. -/
theorem sisrBlockN_update_D_of_I (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ)
    {i j : SISRClassS V k} {v : V} (hv : j.1 v = .I)
    (hij : i.1 = Function.update j.1 v .D) :
    i ≠ j ∧ sisrBlockN H f τ γ β k i j = β := by
  have hne : i ≠ j := fun h ↦
    sisrState_update_ne_self (by rw [hv]; decide) (hij.symm.trans (congrArg Subtype.val h))
  refine ⟨hne, ?_⟩
  rw [sisrBlockN_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Finset.sum_eq_single v]
  · simp [hv, hij]
  · intro w _ hwv
    have hnot : ¬ (j.1 w = .I ∧ i.1 = Function.update j.1 w .D) := by
      rintro ⟨hw, heq⟩
      have hvw := (update_eq_update_iff_of_ne (by rw [hv]; decide) (by rw [hw]; decide)).mp
        (hij.symm.trans heq)
      exact hwv hvw.1.symm
    simp [hnot]
  · intro hv_mem; exact absurd (Finset.mem_univ v) hv_mem

/-- Super-diagonal infection block `L^k` mapping `R^{k+1}` to `R^k`. -/
noncomputable def sisrBlockL (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ) :
    Matrix (SISRClassS V k) (SISRClassS V (k + 1)) ℝ :=
  fun i j ↦ ∑ v : V,
    if j.1 v = .S ∧ i.1 = Function.update j.1 v .I then sisrNodeInfectionRate H f τ j.1 v else 0

/-- Definitional expansion of `sisrBlockL`. -/
theorem sisrBlockL_def (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ) :
    sisrBlockL H f τ k = fun i j ↦ ∑ v : V,
      if j.1 v = .S ∧ i.1 = Function.update j.1 v .I then
        sisrNodeInfectionRate H f τ j.1 v else 0 := (rfl)

/-- Entrywise evaluation of `sisrBlockL`. -/
@[simp]
theorem sisrBlockL_apply (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ)
    (i : SISRClassS V k) (j : SISRClassS V (k + 1)) :
    sisrBlockL H f τ k i j = ∑ v : V,
      if j.1 v = .S ∧ i.1 = Function.update j.1 v .I then
        sisrNodeInfectionRate H f τ j.1 v else 0 := (rfl)

/-- Extracting the `R^{k-1} → R^k` block of `sisrForwardMatrix` recovers `sisrBlockM`. -/
theorem sisrForwardMatrix_classS_pred_eq_sisrBlockM (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ β : ℝ) (k : ℤ) (i : SISRClassS V k) (j : SISRClassS V (k - 1)) :
    sisrForwardMatrix H f τ γ β i.1 j.1 = sisrBlockM γ k i j := by
  have hne : i.1 ≠ j.1 := fun h ↦ by have hi := i.2; have hj := j.2; rw [h] at hi; omega
  rw [sisrForwardMatrix_of_ne H f τ γ β hne, sisrRate_def, sisrBlockM_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 : ¬ (j.1 v = .S ∧ i.1 = Function.update j.1 v .I) := fun ⟨hv, heq⟩ ↦ by
    have := sisrSusceptibleCount_update_I_of_S hv
    rw [← heq] at this; have hi := i.2; have hj := j.2; omega
  by_cases h2 : j.1 v = .I ∧ i.1 = Function.update j.1 v .S
  · simp [h2]
  · have h3 : ¬ (j.1 v = .I ∧ i.1 = Function.update j.1 v .D) := fun ⟨hv, heq⟩ ↦ by
      have := sisrSusceptibleCount_update_D_of_I hv
      rw [← heq] at this; have hi := i.2; have hj := j.2; omega
    simp [h1, h2, h3]

/-- Extracting the `R^k → R^k` block of `sisrForwardMatrix` recovers `sisrBlockN`. -/
theorem sisrForwardMatrix_classS_same_eq_sisrBlockN (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ β : ℝ) (k : ℤ) (i j : SISRClassS V k) :
    sisrForwardMatrix H f τ γ β i.1 j.1 = sisrBlockN H f τ γ β k i j := by
  by_cases hij : i = j
  · subst hij; rw [sisrForwardMatrix_diag, sisrBlockN_diag]
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    rw [sisrForwardMatrix_of_ne H f τ γ β hne, sisrRate_def, sisrBlockN_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1 : ¬ (j.1 v = .S ∧ i.1 = Function.update j.1 v .I) := fun ⟨hv, heq⟩ ↦ by
      have := sisrSusceptibleCount_update_I_of_S hv
      rw [← heq] at this; have hi := i.2; have hj := j.2; omega
    have h2 : ¬ (j.1 v = .I ∧ i.1 = Function.update j.1 v .S) := fun ⟨hv, heq⟩ ↦ by
      have := sisrSusceptibleCount_update_S_of_I hv
      rw [← heq] at this; have hi := i.2; have hj := j.2; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

/-- Extracting the `R^{k+1} → R^k` block of `sisrForwardMatrix` recovers `sisrBlockL`. -/
theorem sisrForwardMatrix_classS_succ_eq_sisrBlockL (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ β : ℝ) (k : ℤ) (i : SISRClassS V k) (j : SISRClassS V (k + 1)) :
    sisrForwardMatrix H f τ γ β i.1 j.1 = sisrBlockL H f τ k i j := by
  have hne : i.1 ≠ j.1 := fun h ↦ by have hi := i.2; have hj := j.2; rw [h] at hi; omega
  rw [sisrForwardMatrix_of_ne H f τ γ β hne, sisrRate_def, sisrBlockL_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h1 : j.1 v = .S ∧ i.1 = Function.update j.1 v .I
  · simp [h1]
  · have h2 : ¬ (j.1 v = .I ∧ i.1 = Function.update j.1 v .S) := fun ⟨hv, heq⟩ ↦ by
      have := sisrSusceptibleCount_update_S_of_I hv
      rw [← heq] at this; have hi := i.2; have hj := j.2; omega
    have h3 : ¬ (j.1 v = .I ∧ i.1 = Function.update j.1 v .D) := fun ⟨hv, heq⟩ ↦ by
      have := sisrSusceptibleCount_update_D_of_I hv
      rw [← heq] at this; have hi := i.2; have hj := j.2; omega
    simp [h1, h2, h3]

/-- Entries of `sisrForwardMatrix` between `R^m` and `R^k` vanish whenever `|m - k| > 1`. -/
theorem sisrForwardMatrix_classS_eq_zero_of_ne (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ β : ℝ) {k m : ℤ} (hm1 : m ≠ k - 1) (hm0 : m ≠ k) (hm2 : m ≠ k + 1)
    (i : SISRClassS V k) (j : SISRClassS V m) :
    sisrForwardMatrix H f τ γ β i.1 j.1 = 0 := by
  have hne : i.1 ≠ j.1 := fun h ↦ hm0 (by have hi := i.2; have hj := j.2; rw [h] at hi; omega)
  rw [sisrForwardMatrix_of_ne H f τ γ β hne]
  by_contra hrate
  rcases sisrSusceptibleCount_diff_of_sisrRate_ne_zero hrate with hdiff | hdiff | hdiff <;>
    have hi := i.2 <;> have hj := j.2 <;> [exact hm1 (by omega); exact hm0 (by omega);
      exact hm2 (by omega)]

/-- Column sum `(e_{k+1} M^{k+1})_j = γ * N_I(j)` for `j ∈ R^k`. -/
theorem sum_col_sisrBlockM_succ (γ : ℝ) (k : ℤ) (j : SISRClassS V k) :
    ∑ i : SISRClassS V (k + 1),
      sisrBlockM γ (k + 1) i ⟨j.1, by rw [add_sub_cancel_right]; exact j.2⟩ =
        γ * (sisrInfectedCount j.1 : ℝ) := by
  simp only [sisrBlockM_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ v : V,
      (∑ i : SISRClassS V (k + 1),
        if j.1 v = .I ∧ i.1 = Function.update j.1 v .S then γ else 0) =
      if j.1 v = .I then γ else 0 := fun v ↦ by
    by_cases hv : j.1 v = .I
    · have hcnt : (sisrSusceptibleCount (Function.update j.1 v .S) : ℤ) = k + 1 := by
        have := sisrSusceptibleCount_update_S_of_I hv; have hj := j.2; omega
      simp_rw [hv, true_and]
      exact sum_ite_fiber (Function.update j.1 v .S) hcnt γ
    · simp [hv]
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v]
  simp [sisrInfectedCount_def, Finset.sum_ite]; ring

/-- Column sum `(e_{k-1} L^{k-1})_j = τ * N_{SI}(j)` for `j ∈ R^k`. -/
theorem sum_col_sisrBlockL_pred (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ) (k : ℤ)
    (j : SISRClassS V k) :
    ∑ i : SISRClassS V (k - 1),
      sisrBlockL H f τ (k - 1) i ⟨j.1, by rw [sub_add_cancel]; exact j.2⟩ =
        τ * sisrTotalSI H f j.1 := by
  simp only [sisrBlockL_apply]
  rw [Finset.sum_comm, mul_sisrTotalSI_eq_sum_nodeRate]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : j.1 v = .S
  · have hcnt : (sisrSusceptibleCount (Function.update j.1 v .I) : ℤ) = k - 1 := by
      have := sisrSusceptibleCount_update_I_of_S hv; have hj := j.2; omega
    simp_rw [hv, true_and]
    exact sum_ite_fiber (Function.update j.1 v .I) hcnt (sisrNodeInfectionRate H f τ j.1 v)
  · simp [hv]

/-- Exact relation between the column sum `(e_k N^k)_j` and the diagonal entry `N^k_{jj}`,
exhibiting the off-diagonal deactivation contribution `+β * N_I(j)`. -/
theorem sum_col_sisrBlockN_eq_diag_add (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ)
    (j : SISRClassS V k) :
    ∑ i : SISRClassS V k, sisrBlockN H f τ γ β k i j =
      sisrBlockN H f τ γ β k j j + β * (sisrInfectedCount j.1 : ℝ) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  congr 1
  have hoff : ∑ i ∈ Finset.univ.erase j, sisrBlockN H f τ γ β k i j =
      ∑ i : SISRClassS V k,
        ∑ v : V, if j.1 v = .I ∧ i.1 = Function.update j.1 v .D then β else 0 := by
    have hself : (∑ v : V, if j.1 v = .I ∧ j.1 = Function.update j.1 v .D then β else 0) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by cases hv : j.1 v <;> simp [hv]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hself, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [sisrBlockN_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hi))]
  rw [hoff, Finset.sum_comm]
  have hterm : ∀ v : V,
      (∑ i : SISRClassS V k,
        if j.1 v = .I ∧ i.1 = Function.update j.1 v .D then β else 0) =
      if j.1 v = .I then β else 0 := fun v ↦ by
    by_cases hv : j.1 v = .I
    · have hcnt : (sisrSusceptibleCount (Function.update j.1 v .D) : ℤ) = k := by
        rw [sisrSusceptibleCount_update_D_of_I hv]; exact j.2
      simp_rw [hv, true_and]
      exact sum_ite_fiber (Function.update j.1 v .D) hcnt β
    · simp [hv]
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v]
  simp [sisrInfectedCount_def, Finset.sum_ite]; ring

/-- Column sum `(e_k N^k)_j = -γ N_I(j) - τ N_{SI}(j)` for `j ∈ R^k`. -/
theorem sum_col_sisrBlockN (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ)
    (j : SISRClassS V k) :
    ∑ i : SISRClassS V k, sisrBlockN H f τ γ β k i j =
      -γ * (sisrInfectedCount j.1 : ℝ) - τ * sisrTotalSI H f j.1 := by
  rw [sum_col_sisrBlockN_eq_diag_add, sisrBlockN_diag]; ring

/-- Column sum identity `(e_k N^k)_j = -(e_{k+1} M^{k+1})_j - (e_{k-1} L^{k-1})_j`. -/
theorem sum_col_sisrBlockN_eq_neg_sum (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ)
    (j : SISRClassS V k) :
    ∑ i : SISRClassS V k, sisrBlockN H f τ γ β k i j =
      -(∑ i : SISRClassS V (k + 1),
          sisrBlockM γ (k + 1) i ⟨j.1, by rw [add_sub_cancel_right]; exact j.2⟩) -
        (∑ i : SISRClassS V (k - 1),
          sisrBlockL H f τ (k - 1) i ⟨j.1, by rw [sub_add_cancel]; exact j.2⟩) := by
  rw [sum_col_sisrBlockN, sum_col_sisrBlockM_succ, sum_col_sisrBlockL_pred]; ring

/-- Column-sum cancellation across the `R^k` block decomposition:
`(e_{k+1} M^{k+1})_j + (e_k N^k)_j + (e_{k-1} L^{k-1})_j = 0`. -/
theorem sum_col_sisrBlockMNL_eq_zero (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ)
    (j : SISRClassS V k) :
    (∑ i : SISRClassS V (k + 1),
        sisrBlockM γ (k + 1) i ⟨j.1, by rw [add_sub_cancel_right]; exact j.2⟩) +
      (∑ i : SISRClassS V k, sisrBlockN H f τ γ β k i j) +
      (∑ i : SISRClassS V (k - 1),
        sisrBlockL H f τ (k - 1) i ⟨j.1, by rw [sub_add_cancel]; exact j.2⟩) = 0 := by
  rw [sum_col_sisrBlockN_eq_neg_sum]; ring

omit [DecidableEq V] in
/-- Restriction of a state-space vector `Y` to the `k`-susceptible class `R^k`. -/
def sisrClassSVec (Y : (V → SISRState) → ℝ) (k : ℤ) : SISRClassS V k → ℝ :=
  fun i ↦ Y i.1

omit [DecidableEq V] in
/-- Definitional expansion of `sisrClassSVec`. -/
theorem sisrClassSVec_def (Y : (V → SISRState) → ℝ) (k : ℤ) :
    sisrClassSVec Y k = fun i ↦ Y i.1 := (rfl)

omit [DecidableEq V] in
/-- Pointwise evaluation of `sisrClassSVec`. -/
@[simp]
theorem sisrClassSVec_apply (Y : (V → SISRState) → ℝ) (k : ℤ) (i : SISRClassS V k) :
    sisrClassSVec Y k i = Y i.1 := (rfl)

/-- Action of `sisrForwardMatrix` on `Y` restricted to `R^k` equals
`M^k Y^{k-1} + N^k Y^k + L^k Y^{k+1}`. -/
theorem sisrForwardMatrix_mulVec_classS (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (y : (V → SISRState) → ℝ) (k : ℤ) (i : SISRClassS V k) :
    (sisrForwardMatrix H f τ γ β *ᵥ y) i.1 =
      (sisrBlockM γ k *ᵥ sisrClassSVec y (k - 1) +
        sisrBlockN H f τ γ β k *ᵥ sisrClassSVec y k +
        sisrBlockL H f τ k *ᵥ sisrClassSVec y (k + 1)) i := by
  rw [Matrix.mulVec, dotProduct, sum_sisr_eq_sum_classS]
  rw [sum_Icc_class_eq_three sisrSusceptibleCount_le_card k
    (fun m j ↦ sisrForwardMatrix H f τ γ β i.1 j.1 * y j.1)
    (fun m hm1 hm0 hm2 j ↦ by
      rw [sisrForwardMatrix_classS_eq_zero_of_ne H f τ γ β hm1 hm0 hm2 i j, zero_mul])]
  have hsum : ∀ (m : ℤ) (M : Matrix (SISRClassS V k) (SISRClassS V m) ℝ),
      (∀ j, sisrForwardMatrix H f τ γ β i.1 j.1 = M i j) →
      ∑ j : SISRClassS V m, sisrForwardMatrix H f τ γ β i.1 j.1 * y j.1 =
        (M *ᵥ sisrClassSVec y m) i := fun m M hM ↦ by
    simp only [Matrix.mulVec, dotProduct, sisrClassSVec_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hM j]
  rw [hsum _ _ (sisrForwardMatrix_classS_pred_eq_sisrBlockM H f τ γ β k i),
    hsum _ _ (sisrForwardMatrix_classS_same_eq_sisrBlockN H f τ γ β k i),
    hsum _ _ (sisrForwardMatrix_classS_succ_eq_sisrBlockL H f τ γ β k i)]; rfl

/-- Block forward ODE on the susceptible-count class `R^k`:
`dY^k/dt = M^k Y^{k-1} + N^k Y^k + L^k Y^{k+1}`. -/
theorem hasDerivAt_sisrClassSVec_of_forwardODE (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    {Y : ℝ → (V → SISRState) → ℝ} {t : ℝ}
    (hode : HasDerivAt Y (sisrForwardMatrix H f τ γ β *ᵥ Y t) t) (k : ℤ) :
    HasDerivAt (fun u ↦ sisrClassSVec (Y u) k)
      (sisrBlockM γ k *ᵥ sisrClassSVec (Y t) (k - 1) +
        sisrBlockN H f τ γ β k *ᵥ sisrClassSVec (Y t) k +
        sisrBlockL H f τ k *ᵥ sisrClassSVec (Y t) (k + 1)) t :=
  hasDerivAt_pi.mpr fun i ↦ ((hasDerivAt_pi.mp hode) i.1).congr_deriv
    (sisrForwardMatrix_mulVec_classS H f τ γ β (Y t) k i)

end ClassSBlocks

/-! ### 6. Mean-value evolution equations and forward semigroup specializations -/

section ExpectedODE

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total mass of any solution to `dX/dt = sisrForwardMatrix *ᵥ X` has zero time derivative. -/
theorem hasDerivAt_sisrSum_of_forwardODE (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    {X : ℝ → (V → SISRState) → ℝ} {t : ℝ}
    (hode : HasDerivAt X (sisrForwardMatrix H f τ γ β *ᵥ X t) t) :
    HasDerivAt (fun u ↦ ∑ σ : V → SISRState, X u σ) 0 t := by
  have hobs := hasDerivAt_observable_of_forwardODE t hode (fun _ ↦ (1 : ℝ))
  have hfun : (fun u ↦ ∑ σ : V → SISRState, (1 : ℝ) * X u σ) =
      fun u ↦ ∑ σ : V → SISRState, X u σ := by ext u; simp
  rw [hfun] at hobs
  refine hobs.congr_deriv (Finset.sum_eq_zero fun σ _ ↦ ?_)
  rw [Finset.sum_congr rfl fun ω _ ↦ one_mul _, sum_col_sisrForwardMatrix_eq_zero, zero_mul]

private theorem sum_sisrInfectedCount_mul_forwardMatrix (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ β : ℝ) (σ : V → SISRState) :
    ∑ σ' : V → SISRState, (sisrInfectedCount σ' : ℝ) * sisrForwardMatrix H f τ γ β σ' σ =
      τ * sisrTotalSI H f σ - (γ + β) * (sisrInfectedCount σ : ℝ) := by
  let k : ℤ := sisrInfectedCount σ
  let j : SISRClassI V k := ⟨σ, rfl⟩
  rw [sum_sisr_eq_sum_classI, sum_Icc_class_eq_three sisrInfectedCount_le_card k
    (fun m i ↦ (sisrInfectedCount i.1 : ℝ) * sisrForwardMatrix H f τ γ β i.1 σ)
    (fun m hm1 hm0 hm2 i ↦ by
      rw [sisrForwardMatrix_classI_eq_zero_of_ne H f τ γ β (by omega) (by omega) (by omega) i j,
        mul_zero])]
  have hC : ∑ i : SISRClassI V (k - 1),
      (sisrInfectedCount i.1 : ℝ) * sisrForwardMatrix H f τ γ β i.1 σ =
      ((k : ℝ) - 1) * ((k : ℝ) * (γ + β)) := by
    rw [← sum_col_sisrBlockC1_pred γ β k j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(by exact_mod_cast i.2 : (sisrInfectedCount i.1 : ℝ) = (k : ℝ) - 1),
      sisrForwardMatrix_classI_succ_eq_sisrBlockC1 H f τ γ β (k - 1) i
        ⟨j.1, by rw [sub_add_cancel]⟩]
  have hB : ∑ i : SISRClassI V k,
      (sisrInfectedCount i.1 : ℝ) * sisrForwardMatrix H f τ γ β i.1 σ =
      (k : ℝ) * (-τ * sisrTotalSI H f σ - (k : ℝ) * (γ + β)) := by
    rw [show -τ * sisrTotalSI H f σ - (k : ℝ) * (γ + β) =
        ∑ i : SISRClassI V k, sisrBlockB1 H f τ γ β k i j
      from (sum_col_sisrBlockB1 H f τ γ β k j).symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(by exact_mod_cast i.2 : (sisrInfectedCount i.1 : ℝ) = (k : ℝ)),
      sisrForwardMatrix_classI_same_eq_sisrBlockB1 H f τ γ β k i j]
  have hA : ∑ i : SISRClassI V (k + 1),
      (sisrInfectedCount i.1 : ℝ) * sisrForwardMatrix H f τ γ β i.1 σ =
      ((k : ℝ) + 1) * (τ * sisrTotalSI H f σ) := by
    rw [show τ * sisrTotalSI H f σ = ∑ i : SISRClassI V (k + 1),
        sisrBlockA1 H f τ (k + 1) i ⟨j.1, by rw [add_sub_cancel_right]⟩
      from (sum_col_sisrBlockA1_succ H f τ k j).symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(by exact_mod_cast i.2 : (sisrInfectedCount i.1 : ℝ) = (k : ℝ) + 1),
      sisrForwardMatrix_classI_pred_eq_sisrBlockA1 H f τ γ β (k + 1) i
        ⟨j.1, by rw [add_sub_cancel_right]⟩]
  rw [hC, hB, hA]
  have hk : (k : ℝ) = (sisrInfectedCount σ : ℝ) := rfl
  rw [hk]; ring

private theorem sum_sisrSusceptibleCount_mul_forwardMatrix (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ β : ℝ) (σ : V → SISRState) :
    ∑ σ' : V → SISRState, (sisrSusceptibleCount σ' : ℝ) * sisrForwardMatrix H f τ γ β σ' σ =
      γ * (sisrInfectedCount σ : ℝ) - τ * sisrTotalSI H f σ := by
  let k : ℤ := sisrSusceptibleCount σ
  let j : SISRClassS V k := ⟨σ, rfl⟩
  rw [sum_sisr_eq_sum_classS, sum_Icc_class_eq_three sisrSusceptibleCount_le_card k
    (fun m i ↦ (sisrSusceptibleCount i.1 : ℝ) * sisrForwardMatrix H f τ γ β i.1 σ)
    (fun m hm1 hm0 hm2 i ↦ by
      rw [sisrForwardMatrix_classS_eq_zero_of_ne H f τ γ β (by omega) (by omega) (by omega) i j,
        mul_zero])]
  have hL : ∑ i : SISRClassS V (k - 1),
      (sisrSusceptibleCount i.1 : ℝ) * sisrForwardMatrix H f τ γ β i.1 σ =
      ((k : ℝ) - 1) * (τ * sisrTotalSI H f σ) := by
    rw [show τ * sisrTotalSI H f σ = ∑ i : SISRClassS V (k - 1),
        sisrBlockL H f τ (k - 1) i ⟨j.1, by rw [sub_add_cancel]⟩
      from (sum_col_sisrBlockL_pred H f τ k j).symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(by exact_mod_cast i.2 : (sisrSusceptibleCount i.1 : ℝ) = (k : ℝ) - 1),
      sisrForwardMatrix_classS_succ_eq_sisrBlockL H f τ γ β (k - 1) i
        ⟨j.1, by rw [sub_add_cancel]⟩]
  have hN : ∑ i : SISRClassS V k,
      (sisrSusceptibleCount i.1 : ℝ) * sisrForwardMatrix H f τ γ β i.1 σ =
      (k : ℝ) * (-γ * (sisrInfectedCount σ : ℝ) - τ * sisrTotalSI H f σ) := by
    rw [show -γ * (sisrInfectedCount σ : ℝ) - τ * sisrTotalSI H f σ =
        ∑ i : SISRClassS V k, sisrBlockN H f τ γ β k i j
      from (sum_col_sisrBlockN H f τ γ β k j).symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(by exact_mod_cast i.2 : (sisrSusceptibleCount i.1 : ℝ) = (k : ℝ)),
      sisrForwardMatrix_classS_same_eq_sisrBlockN H f τ γ β k i j]
  have hM : ∑ i : SISRClassS V (k + 1),
      (sisrSusceptibleCount i.1 : ℝ) * sisrForwardMatrix H f τ γ β i.1 σ =
      ((k : ℝ) + 1) * (γ * (sisrInfectedCount σ : ℝ)) := by
    rw [show γ * (sisrInfectedCount σ : ℝ) = ∑ i : SISRClassS V (k + 1),
        sisrBlockM γ (k + 1) i ⟨j.1, by rw [add_sub_cancel_right]⟩
      from (sum_col_sisrBlockM_succ γ k j).symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(by exact_mod_cast i.2 : (sisrSusceptibleCount i.1 : ℝ) = (k : ℝ) + 1),
      sisrForwardMatrix_classS_pred_eq_sisrBlockM H f τ γ β (k + 1) i
        ⟨j.1, by rw [add_sub_cancel_right]⟩]
  rw [hL, hN, hM]; ring

/-- Evolution of the expected infected count: `d[I]/dt = τ * [SI] - (γ + β) * [I]`. -/
theorem hasDerivAt_sisrExpectedI_of_forwardODE (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    {X : ℝ → (V → SISRState) → ℝ} {t : ℝ}
    (hode : HasDerivAt X (sisrForwardMatrix H f τ γ β *ᵥ X t) t) :
    HasDerivAt (fun u ↦ sisrExpectedI (X u))
      (τ * sisrExpectedSI H f (X t) - (γ + β) * sisrExpectedI (X t)) t := by
  have hobs := hasDerivAt_observable_of_forwardODE t hode (fun σ ↦ (sisrInfectedCount σ : ℝ))
  have hfun : (fun u ↦ ∑ σ : V → SISRState, (sisrInfectedCount σ : ℝ) * X u σ) =
      fun u ↦ sisrExpectedI (X u) := by ext u; exact (sisrExpectedI_def (X u)).symm
  rw [hfun] at hobs
  refine hobs.congr_deriv ?_
  simp_rw [sum_sisrInfectedCount_mul_forwardMatrix, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum, sisrExpectedSI_def, sisrExpectedI_def]

/-- Evolution of the expected susceptible count: `d[S]/dt = γ * [I] - τ * [SI]`. -/
theorem hasDerivAt_sisrExpectedS_of_forwardODE (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    {X : ℝ → (V → SISRState) → ℝ} {t : ℝ}
    (hode : HasDerivAt X (sisrForwardMatrix H f τ γ β *ᵥ X t) t) :
    HasDerivAt (fun u ↦ sisrExpectedS (X u))
      (γ * sisrExpectedI (X t) - τ * sisrExpectedSI H f (X t)) t := by
  have hobs := hasDerivAt_observable_of_forwardODE t hode (fun σ ↦ (sisrSusceptibleCount σ : ℝ))
  have hfun : (fun u ↦ ∑ σ : V → SISRState, (sisrSusceptibleCount σ : ℝ) * X u σ) =
      fun u ↦ sisrExpectedS (X u) := by ext u; exact (sisrExpectedS_def (X u)).symm
  rw [hfun] at hobs
  refine hobs.congr_deriv ?_
  simp_rw [sum_sisrSusceptibleCount_mul_forwardMatrix, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum, sisrExpectedI_def, sisrExpectedSI_def]

/-- Evolution of the expected deactivated count: `d[D]/dt = β * [I]`. -/
theorem hasDerivAt_sisrExpectedD_of_forwardODE (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    {X : ℝ → (V → SISRState) → ℝ} {t : ℝ}
    (hode : HasDerivAt X (sisrForwardMatrix H f τ γ β *ᵥ X t) t) :
    HasDerivAt (fun u ↦ sisrExpectedD (X u)) (β * sisrExpectedI (X t)) t := by
  have hS := hasDerivAt_sisrExpectedS_of_forwardODE H f τ γ β hode
  have hI := hasDerivAt_sisrExpectedI_of_forwardODE H f τ γ β hode
  have hsum := (hasDerivAt_sisrSum_of_forwardODE H f τ γ β hode).const_mul (Fintype.card V : ℝ)
  have hfun : (fun u ↦ sisrExpectedD (X u)) =
      fun u ↦ (Fintype.card V : ℝ) * (∑ σ : V → SISRState, X u σ) -
        sisrExpectedS (X u) - sisrExpectedI (X u) := by
    ext u; linarith [sisrExpectedS_add_sisrExpectedI_add_sisrExpectedD (X u)]
  rw [hfun]
  exact ((hsum.sub hS).sub hI).congr_deriv (by ring)

/-! ### 7. Semigroup specialization and boundary regimes -/

/-- Forward distribution `t ↦ p₀ ᵥ* exp(t • sisrGenerator H f τ γ β)` of the SISR process. -/
noncomputable def sisrDist (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (p₀ : (V → SISRState) → ℝ) (t : ℝ) : (V → SISRState) → ℝ :=
  p₀ ᵥ* NormedSpace.exp (t • sisrGenerator H f τ γ β)

/-- Definitional expansion of `sisrDist`. -/
theorem sisrDist_def (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (p₀ : (V → SISRState) → ℝ) (t : ℝ) :
    sisrDist H f τ γ β p₀ t = p₀ ᵥ* NormedSpace.exp (t • sisrGenerator H f τ γ β) := (rfl)

/-- At `t = 0`, `sisrDist` equals the initial distribution `p₀`. -/
@[simp]
theorem sisrDist_zero (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (p₀ : (V → SISRState) → ℝ) : sisrDist H f τ γ β p₀ 0 = p₀ := by simp [sisrDist_def]

/-- `sisrDist` preserves probability distributions for all `t ≥ 0` under nonnegative parameters
and weights. -/
theorem isProbDist_sisrDist (H : Hypergraph V) {f : ℤ → ℝ} {τ γ β : ℝ}
    (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hf : ∀ n : ℕ, 0 ≤ f (n : ℤ))
    {p₀ : (V → SISRState) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsProbDist (sisrDist H f τ γ β p₀ t) :=
  isProbDist_forwardSemigroup (sisrGenerator_isMarkovGenerator H hτ hγ hβ hf) hp₀ ht

/-- `sisrDist` satisfies the Kolmogorov forward ODE `dp/dt = sisrForwardMatrix *ᵥ p`. -/
theorem hasDerivAt_sisrDist (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (p₀ : (V → SISRState) → ℝ) (t : ℝ) :
    HasDerivAt (sisrDist H f τ γ β p₀)
      (sisrForwardMatrix H f τ γ β *ᵥ sisrDist H f τ γ β p₀ t) t :=
  hasDerivAt_forwardSemigroup (sisrGenerator H f τ γ β) p₀ t

/-- `S^k`-block forward ODE along the SISR semigroup `sisrDist`. -/
theorem hasDerivAt_sisrClassIVec_sisrDist (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (p₀ : (V → SISRState) → ℝ) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun u ↦ sisrClassIVec (sisrDist H f τ γ β p₀ u) k)
      (sisrBlockA1 H f τ k *ᵥ sisrClassIVec (sisrDist H f τ γ β p₀ t) (k - 1) +
        sisrBlockB1 H f τ γ β k *ᵥ sisrClassIVec (sisrDist H f τ γ β p₀ t) k +
        sisrBlockC1 γ β k *ᵥ sisrClassIVec (sisrDist H f τ γ β p₀ t) (k + 1)) t :=
  hasDerivAt_sisrClassIVec_of_forwardODE H f τ γ β (hasDerivAt_sisrDist H f τ γ β p₀ t) k

/-- `R^k`-block forward ODE along the SISR semigroup `sisrDist`. -/
theorem hasDerivAt_sisrClassSVec_sisrDist (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (p₀ : (V → SISRState) → ℝ) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun u ↦ sisrClassSVec (sisrDist H f τ γ β p₀ u) k)
      (sisrBlockM γ k *ᵥ sisrClassSVec (sisrDist H f τ γ β p₀ t) (k - 1) +
        sisrBlockN H f τ γ β k *ᵥ sisrClassSVec (sisrDist H f τ γ β p₀ t) k +
        sisrBlockL H f τ k *ᵥ sisrClassSVec (sisrDist H f τ γ β p₀ t) (k + 1)) t :=
  hasDerivAt_sisrClassSVec_of_forwardODE H f τ γ β (hasDerivAt_sisrDist H f τ γ β p₀ t) k

/-- Semigroup specialization of `d[I]/dt = τ * [SI] - (γ + β) * [I]`. -/
theorem hasDerivAt_sisrExpectedI_sisrDist (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (p₀ : (V → SISRState) → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ sisrExpectedI (sisrDist H f τ γ β p₀ u))
      (τ * sisrExpectedSI H f (sisrDist H f τ γ β p₀ t) -
        (γ + β) * sisrExpectedI (sisrDist H f τ γ β p₀ t)) t :=
  hasDerivAt_sisrExpectedI_of_forwardODE H f τ γ β (hasDerivAt_sisrDist H f τ γ β p₀ t)

/-- Semigroup specialization of `d[S]/dt = γ * [I] - τ * [SI]`. -/
theorem hasDerivAt_sisrExpectedS_sisrDist (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (p₀ : (V → SISRState) → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ sisrExpectedS (sisrDist H f τ γ β p₀ u))
      (γ * sisrExpectedI (sisrDist H f τ γ β p₀ t) -
        τ * sisrExpectedSI H f (sisrDist H f τ γ β p₀ t)) t :=
  hasDerivAt_sisrExpectedS_of_forwardODE H f τ γ β (hasDerivAt_sisrDist H f τ γ β p₀ t)

/-- Semigroup specialization of `d[D]/dt = β * [I]`. -/
theorem hasDerivAt_sisrExpectedD_sisrDist (H : Hypergraph V) (f : ℤ → ℝ) (τ γ β : ℝ)
    (p₀ : (V → SISRState) → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ sisrExpectedD (sisrDist H f τ γ β p₀ u))
      (β * sisrExpectedI (sisrDist H f τ γ β p₀ t)) t :=
  hasDerivAt_sisrExpectedD_of_forwardODE H f τ γ β (hasDerivAt_sisrDist H f τ γ β p₀ t)

/-- Total expected compartment count conservation `[S] + [I] + [D] = N` along `sisrDist`. -/
theorem sisrExpectedS_add_sisrExpectedI_add_sisrExpectedD_sisrDist (H : Hypergraph V)
    {f : ℤ → ℝ} {τ γ β : ℝ} (hτ : 0 ≤ τ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    (hf : ∀ n : ℕ, 0 ≤ f (n : ℤ)) {p₀ : (V → SISRState) → ℝ}
    (hp₀ : ProbabilityTheory.IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    sisrExpectedS (sisrDist H f τ γ β p₀ t) + sisrExpectedI (sisrDist H f τ γ β p₀ t) +
        sisrExpectedD (sisrDist H f τ γ β p₀ t) =
      (Fintype.card V : ℝ) :=
  sisrExpectedS_add_sisrExpectedI_add_sisrExpectedD_of_isProbDist
    (isProbDist_sisrDist H hτ hγ hβ hf hp₀ ht)

/-- When `β = 0`, the expected deactivated count has zero time derivative (`d[D]/dt = 0`). -/
theorem hasDerivAt_sisrExpectedD_sisrDist_of_beta_zero (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ : ℝ) (p₀ : (V → SISRState) → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ sisrExpectedD (sisrDist H f τ γ 0 p₀ u)) 0 t := by
  simpa using hasDerivAt_sisrExpectedD_sisrDist H f τ γ 0 p₀ t

/-- When `β = 0`, the expected deactivated count `[D](t)` remains constant in time. -/
theorem sisrExpectedD_sisrDist_eq_of_beta_zero (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ : ℝ) (p₀ : (V → SISRState) → ℝ) (t : ℝ) :
    sisrExpectedD (sisrDist H f τ γ 0 p₀ t) = sisrExpectedD p₀ := by
  have hd : ∀ u, HasDerivAt (fun s ↦ sisrExpectedD (sisrDist H f τ γ 0 p₀ s)) 0 u :=
    hasDerivAt_sisrExpectedD_sisrDist_of_beta_zero H f τ γ p₀
  simpa using is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
    (fun u ↦ (hd u).deriv) t 0

/-- When `β = 0`, the infected-count derivative recovers `d[I]/dt = τ * [SI] - γ * [I]`. -/
theorem hasDerivAt_sisrExpectedI_sisrDist_of_beta_zero (H : Hypergraph V) (f : ℤ → ℝ)
    (τ γ : ℝ) (p₀ : (V → SISRState) → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ sisrExpectedI (sisrDist H f τ γ 0 p₀ u))
      (τ * sisrExpectedSI H f (sisrDist H f τ γ 0 p₀ t) -
        γ * sisrExpectedI (sisrDist H f τ γ 0 p₀ t)) t := by
  simpa using hasDerivAt_sisrExpectedI_sisrDist H f τ γ 0 p₀ t

/-- SIR-style specialization `γ = 0`: `d[S]/dt = -τ * [SI]`. -/
theorem hasDerivAt_sisrExpectedS_sisrDist_of_gamma_zero (H : Hypergraph V) (f : ℤ → ℝ)
    (τ β : ℝ) (p₀ : (V → SISRState) → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ sisrExpectedS (sisrDist H f τ 0 β p₀ u))
      (-(τ * sisrExpectedSI H f (sisrDist H f τ 0 β p₀ t))) t := by
  simpa using hasDerivAt_sisrExpectedS_sisrDist H f τ 0 β p₀ t

/-- SIR-style specialization `γ = 0`: `d[I]/dt = τ * [SI] - β * [I]`. -/
theorem hasDerivAt_sisrExpectedI_sisrDist_of_gamma_zero (H : Hypergraph V) (f : ℤ → ℝ)
    (τ β : ℝ) (p₀ : (V → SISRState) → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ sisrExpectedI (sisrDist H f τ 0 β p₀ u))
      (τ * sisrExpectedSI H f (sisrDist H f τ 0 β p₀ t) -
        β * sisrExpectedI (sisrDist H f τ 0 β p₀ t)) t := by
  simpa using hasDerivAt_sisrExpectedI_sisrDist H f τ 0 β p₀ t

/-- SIR-style specialization `γ = 0`: `d[D]/dt = β * [I]`. -/
theorem hasDerivAt_sisrExpectedD_sisrDist_of_gamma_zero (H : Hypergraph V) (f : ℤ → ℝ)
    (τ β : ℝ) (p₀ : (V → SISRState) → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ sisrExpectedD (sisrDist H f τ 0 β p₀ u))
      (β * sisrExpectedI (sisrDist H f τ 0 β p₀ t)) t :=
  hasDerivAt_sisrExpectedD_sisrDist H f τ 0 β p₀ t

end ExpectedODE

/-! ### 8. Concrete nontrivial positive witness on `Fin 3` -/

section Witness

/-- Concrete `3`-vertex hypergraph with a `2`-edge `{0, 1}` and a `3`-edge `{0, 1, 2}`. -/
noncomputable def sisrWitnessHypergraph : Hypergraph (Fin 3) :=
  (Hypergraph.completeOn (Set.univ : Set (Fin 3))).spanningSub
    ({{(0 : Fin 3), 1}, {(0 : Fin 3), 1, 2}} : Set (Set (Fin 3)))

/-- Definitional expansion of `sisrWitnessHypergraph`. -/
theorem sisrWitnessHypergraph_def :
    sisrWitnessHypergraph =
      (Hypergraph.completeOn (Set.univ : Set (Fin 3))).spanningSub
        ({{(0 : Fin 3), 1}, {(0 : Fin 3), 1, 2}} : Set (Set (Fin 3))) := (rfl)

/-- Linear infection weight function `n ↦ (n : ℝ)` on `ℤ`. -/
def sisrWitnessF : ℤ → ℝ := fun n ↦ (n : ℝ)

/-- Definitional expansion of `sisrWitnessF`. -/
theorem sisrWitnessF_def : sisrWitnessF = fun n : ℤ ↦ (n : ℝ) := (rfl)

/-- Pointwise evaluation of `sisrWitnessF`. -/
@[simp] theorem sisrWitnessF_apply (n : ℤ) : sisrWitnessF n = (n : ℝ) := (rfl)

/-- Concrete initial configuration on `Fin 3` placing node `0` in `I`, `1` in `S`, `2` in `D`. -/
def sisrWitnessInitState : Fin 3 → SISRState
  | 0 => .I
  | 1 => .S
  | 2 => .D

/-- Value of `sisrWitnessInitState` at vertex `0`. -/
@[simp] theorem sisrWitnessInitState_zero : sisrWitnessInitState 0 = .I := (rfl)

/-- Value of `sisrWitnessInitState` at vertex `1`. -/
@[simp] theorem sisrWitnessInitState_one : sisrWitnessInitState 1 = .S := (rfl)

/-- Value of `sisrWitnessInitState` at vertex `2`. -/
@[simp] theorem sisrWitnessInitState_two : sisrWitnessInitState 2 = .D := (rfl)

/-- Point-mass initial probability distribution concentrated at `sisrWitnessInitState`. -/
def sisrWitnessInitDist : (Fin 3 → SISRState) → ℝ :=
  fun σ ↦ if σ = sisrWitnessInitState then 1 else 0

/-- Definitional expansion of `sisrWitnessInitDist`. -/
theorem sisrWitnessInitDist_def :
    sisrWitnessInitDist = fun σ ↦ if σ = sisrWitnessInitState then (1 : ℝ) else 0 := (rfl)

/-- Pointwise evaluation of `sisrWitnessInitDist`. -/
@[simp]
theorem sisrWitnessInitDist_apply (σ : Fin 3 → SISRState) :
    sisrWitnessInitDist σ = if σ = sisrWitnessInitState then 1 else 0 := (rfl)

/-- `sisrWitnessInitDist` is a genuine probability distribution on `Fin 3 → SISRState`. -/
theorem isProbDist_sisrWitnessInitDist : ProbabilityTheory.IsProbDist sisrWitnessInitDist := by
  refine ⟨fun σ ↦ by rw [sisrWitnessInitDist_apply]; split_ifs <;> positivity, ?_⟩
  simp [sisrWitnessInitDist_apply]

/-- Infected count of `sisrWitnessInitState` equals `1`. -/
theorem sisrInfectedCount_witnessInitState : sisrInfectedCount sisrWitnessInitState = 1 := by
  rw [sisrInfectedCount_def]
  have hfilt : Finset.univ.filter (fun v : Fin 3 ↦ sisrWitnessInitState v = .I) = {0} := by
    ext v; fin_cases v <;> simp
  rw [hfilt, Finset.card_singleton]

/-- Susceptible count of `sisrWitnessInitState` equals `1`. -/
theorem sisrSusceptibleCount_witnessInitState :
    sisrSusceptibleCount sisrWitnessInitState = 1 := by
  rw [sisrSusceptibleCount_def]
  have hfilt : Finset.univ.filter (fun v : Fin 3 ↦ sisrWitnessInitState v = .S) = {1} := by
    ext v; fin_cases v <;> simp
  rw [hfilt, Finset.card_singleton]

/-- Concrete witness generator on `Fin 3` with strictly positive parameters `τ = 1`,
`γ = 1 / 2`, `β = 1 / 3` is a Markov generator. -/
theorem sisrWitnessGenerator_isMarkovGenerator :
    (sisrGenerator sisrWitnessHypergraph sisrWitnessF 1 (1 / 2) (1 / 3)).IsMarkovGenerator :=
  sisrGenerator_isMarkovGenerator sisrWitnessHypergraph (by positivity) (by positivity)
    (by positivity) (fun n ↦ by simp)

/-- Concrete witness forward distribution `sisrDist` preserves `IsProbDist` for all `t ≥ 0`. -/
theorem isProbDist_sisrWitnessDist {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsProbDist
      (sisrDist sisrWitnessHypergraph sisrWitnessF 1 (1 / 2) (1 / 3) sisrWitnessInitDist t) :=
  isProbDist_sisrDist sisrWitnessHypergraph (by positivity) (by positivity) (by positivity)
    (fun n ↦ by simp) isProbDist_sisrWitnessInitDist ht

/-- Concrete witness forward distribution satisfies all three mean-value ODEs and compartment
conservation `[S] + [I] + [D] = 3` for all `t ≥ 0`. -/
theorem sisrWitnessDist_theorem6 {t : ℝ} (ht : 0 ≤ t) :
    let dist :=
      sisrDist sisrWitnessHypergraph sisrWitnessF 1 (1 / 2) (1 / 3) sisrWitnessInitDist
    HasDerivAt (fun u ↦ sisrExpectedI (dist u))
        (1 * sisrExpectedSI sisrWitnessHypergraph sisrWitnessF (dist t) -
          (1 / 2 + 1 / 3) * sisrExpectedI (dist t)) t ∧
      HasDerivAt (fun u ↦ sisrExpectedS (dist u))
        ((1 / 2) * sisrExpectedI (dist t) -
          1 * sisrExpectedSI sisrWitnessHypergraph sisrWitnessF (dist t)) t ∧
      HasDerivAt (fun u ↦ sisrExpectedD (dist u))
        ((1 / 3) * sisrExpectedI (dist t)) t ∧
      sisrExpectedS (dist t) + sisrExpectedI (dist t) + sisrExpectedD (dist t) = 3 := by
  refine ⟨hasDerivAt_sisrExpectedI_sisrDist _ _ _ _ _ _ t,
    hasDerivAt_sisrExpectedS_sisrDist _ _ _ _ _ _ t,
    hasDerivAt_sisrExpectedD_sisrDist _ _ _ _ _ _ t, ?_⟩
  simpa using sisrExpectedS_add_sisrExpectedI_add_sisrExpectedD_sisrDist sisrWitnessHypergraph
    (by positivity) (by positivity) (by positivity) (fun n ↦ by simp)
    isProbDist_sisrWitnessInitDist ht

/-- Concrete `R^1` off-diagonal deactivation entry in `sisrBlockN` is strictly positive
(`1 / 3`), demonstrating that `N^1` is non-diagonal and `N^1_{jj} ≠ (e_1 N^1)_j`. -/
theorem sisrWitnessBlockN_offDiag_pos :
    let j : SISRClassS (Fin 3) 1 :=
      ⟨sisrWitnessInitState, by exact_mod_cast sisrSusceptibleCount_witnessInitState⟩
    let i : SISRClassS (Fin 3) 1 :=
      ⟨Function.update sisrWitnessInitState 0 .D, by
        rw [sisrSusceptibleCount_update_D_of_I sisrWitnessInitState_zero]
        exact_mod_cast sisrSusceptibleCount_witnessInitState⟩
    i ≠ j ∧
      sisrBlockN sisrWitnessHypergraph sisrWitnessF 1 (1 / 2) (1 / 3) 1 i j = 1 / 3 ∧
      ∑ r : SISRClassS (Fin 3) 1,
          sisrBlockN sisrWitnessHypergraph sisrWitnessF 1 (1 / 2) (1 / 3) 1 r j =
        sisrBlockN sisrWitnessHypergraph sisrWitnessF 1 (1 / 2) (1 / 3) 1 j j + 1 / 3 := by
  intro j i
  have hdeact := sisrBlockN_update_D_of_I sisrWitnessHypergraph sisrWitnessF 1 (1 / 2) (1 / 3) 1
    (i := i) (j := j) sisrWitnessInitState_zero rfl
  refine ⟨hdeact.1, hdeact.2, ?_⟩
  simpa [j, sisrInfectedCount_witnessInitState] using
    sum_col_sisrBlockN_eq_diag_add sisrWitnessHypergraph sisrWitnessF 1 (1 / 2) (1 / 3) 1 j

end Witness

end

end Papers.arxiv_2112_15427

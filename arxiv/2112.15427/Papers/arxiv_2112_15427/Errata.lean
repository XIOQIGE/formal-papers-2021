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

public import Papers.arxiv_2112_15427.SISModel
public import Papers.arxiv_2112_15427.SISRModel
public import Papers.arxiv_2112_15427.BiUniformMeanField

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancy Counterexamples and Verified Repairs for `arXiv:2112.15427v1`

Formal counterexamples and repairs on genuine hypergraph and CTMC carriers under standard Lean
axioms for the five statement discrepancies in `Paperarxiv.tex` (`arXiv:2112.15427v1`).

## Main declarations

* `Papers.arxiv_2112_15427.erratum_def3_missing_tau`,
  `Papers.arxiv_2112_15427.def3_rate_repaired`: Definition 3 display missing `τ` factor and its
  repaired rate identity (`Paperarxiv.tex:44-46`).
* `Papers.arxiv_2112_15427.erratum_sisBlockB_diag`,
  `Papers.arxiv_2112_15427.sisBlockB_repaired_colSum`: SIS diagonal block formula
  `N_{SI} - γ(k + 1)` violating column-sum zero vs. `-τ N_{SI} - γ k` (`Paperarxiv.tex:93-95`).
* `Papers.arxiv_2112_15427.erratum_sisrBlockN_diag_ne_colSum`,
  `Papers.arxiv_2112_15427.erratum_sisrBlockN_fin3_witness`,
  `Papers.arxiv_2112_15427.sisrBlockN_repaired_colSum`: SISR `R^k`-block `N^k` containing
  off-diagonal `I → D` entries so `N^k_{ii} ≠ (e_k N^k)_i` (`Paperarxiv.tex:160, 178`).
* `Papers.arxiv_2112_15427.erratum_deactivation_threshold_gt_one`,
  `Papers.arxiv_2112_15427.deactivation_threshold_repaired`: stochastic simulation upper
  threshold `2 - exp(-β δt) + exp(-γ δt) > 1` vs. `- exp(-γ δt)` (`Paperarxiv.tex:236`).
* `Papers.arxiv_2112_15427.erratum_steadyState_meanField`,
  `Papers.arxiv_2112_15427.erratum_steadyState_exact_ctmc`: non-uniqueness of the disease-free
  steady states `(s, 0, N - s)` in both the closed mean-field ODE and the exact SISR CTMC
  (`Paperarxiv.tex:240`).

## Source correspondence

* `Paperarxiv.tex:44-46` (Definition 3): `erratum_def3_missing_tau`, `def3_rate_repaired`.
* `Paperarxiv.tex:93-95` (SIS `B^k`): `erratum_sisBlockB_diag`, `sisBlockB_repaired_colSum`.
* `Paperarxiv.tex:160,178` (SISR `N^k`): `erratum_sisrBlockN_diag_ne_colSum`,
  `erratum_sisrBlockN_fin3_witness`, `sisrBlockN_repaired_colSum`.
* `Paperarxiv.tex:236` (simulation threshold): `erratum_deactivation_threshold_gt_one`,
  `deactivation_threshold_repaired`.
* `Paperarxiv.tex:240` (steady-state remark): `erratum_steadyState_meanField`,
  `erratum_steadyState_exact_ctmc`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2112_15427

open Hypergraph
open scoped BigOperators Matrix

public section

/-! ### 1. Missing `τ` factor in Definition 3 infection rate display -/

/-- The unscaled edge sum `∑ h ∈ H_v, f(N_h(σ))` omits `τ` and differs from the true
per-node infection rate `sisNodeInfectionRate H f τ σ v` whenever `τ ≠ 1` and the sum is
nonzero (exhibited on `fin3Hypergraph` with `f n = n`, `τ = 2`, `v = 1`). -/
theorem erratum_def3_missing_tau :
    let f : ℤ → ℝ := fun n ↦ (n : ℝ)
    f 0 = 0 ∧ (∀ n : ℕ, 0 ≤ f (n : ℤ)) ∧ fin3InitState 1 = .S ∧
      (∑ h ∈ incEdgeFinset fin3Hypergraph 1, f (sisInfectedInEdge fin3InitState h : ℤ)) ≠
        sisNodeInfectionRate fin3Hypergraph f 2 fin3InitState 1 := by
  intro f
  have hinc : incEdgeFinset fin3Hypergraph 1 = {Set.univ} := by
    ext e
    simp only [mem_incEdgeFinset, fin3Hypergraph_edgeSet, Set.mem_singleton_iff,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.mem_univ (1 : Fin 3)⟩⟩
  have hset : {v : Fin 3 | v ∈ (Set.univ : Set (Fin 3)) ∧ fin3InitState v = .I} = {0} := by
    ext v; fin_cases v <;> simp
  have hcard : sisInfectedInEdge fin3InitState Set.univ = 1 := by
    rw [sisInfectedInEdge_def, hset, Set.ncard_singleton]
  have hsum : ∑ h ∈ incEdgeFinset fin3Hypergraph 1, f (sisInfectedInEdge fin3InitState h : ℤ) =
      1 := by
    simp [f, hinc, hcard]
  refine ⟨by simp [f], fun n ↦ by dsimp only [f]; exact_mod_cast Nat.zero_le n, by simp, ?_⟩
  rw [sisNodeInfectionRate_def, hsum]
  norm_num

/-- Sharp repair for the hypergraph total infection rate at susceptible node `v`:
`r_v = τ * ∑ h ∈ H_v, f(N_h(σ))`. -/
theorem def3_rate_repaired {V : Type*} [Fintype V] (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ)
    (σ : V → SISState) (v : V) :
    sisNodeInfectionRate H f τ σ v =
      τ * ∑ h ∈ incEdgeFinset H v, f (sisInfectedInEdge σ h : ℤ) :=
  sisNodeInfectionRate_def H f τ σ v

/-! ### 2. SIS diagonal block formula `B^k_{ii}` -/

/-- Counterexample showing that the literal formula `N_{SI} - γ(k + 1)` on the diagonal of
`B^k` disagrees with `sisBlockB` and fails column-sum conservation
`(e_{k+1} A^{k+1})_j + B^k_{jj} + (e_{k-1} C^{k-1})_j = 0` on `fin3Hypergraph` (`N = 3`,
`k = 1`, `τ = 1`, `γ = 1`, `f n = n`). -/
theorem erratum_sisBlockB_diag :
    let f : ℤ → ℝ := fun n ↦ (n : ℝ)
    let j : SISClass (Fin 3) 1 := ⟨fin3InitState, by
      rw [sisInfectedCount_def]
      have hf : Finset.univ.filter (fun v : Fin 3 ↦ fin3InitState v = .I) = {0} := by
        ext v; fin_cases v <;> simp
      rw [hf, Finset.card_singleton]; rfl⟩
    let litDiag : ℝ := sisTotalSI fin3Hypergraph f j.1 - 1 * ((1 : ℝ) + 1)
    litDiag ≠ sisBlockB fin3Hypergraph f 1 1 1 j j ∧
      (∑ σ' : SISClass (Fin 3) 2,
          sisBlockA fin3Hypergraph f 1 2 σ' ⟨j.1, by simpa using j.2⟩) +
        litDiag +
        (∑ σ' : SISClass (Fin 3) 0,
          sisBlockC 1 0 σ' ⟨j.1, by simpa using j.2⟩) ≠ 0 := by
  intro f j litDiag
  have hsi : sisTotalSI fin3Hypergraph f j.1 = 2 := by
    have hinc : ∀ v : Fin 3, incEdgeFinset fin3Hypergraph v = {Set.univ} := by
      intro v; ext e
      simp only [mem_incEdgeFinset, fin3Hypergraph_edgeSet, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.mem_univ v⟩⟩
    have hset : {v : Fin 3 | v ∈ (Set.univ : Set (Fin 3)) ∧ fin3InitState v = .I} = {0} := by
      ext v; fin_cases v <;> simp
    have hcard : sisInfectedInEdge fin3InitState Set.univ = 1 := by
      rw [sisInfectedInEdge_def, hset, Set.ncard_singleton]
    rw [sisTotalSI_def]
    simp only [j, hinc, Finset.sum_singleton, hcard, Nat.cast_one]
    rw [Fin.sum_univ_three]
    simp [f]
    norm_num
  have hlit : litDiag = 0 := by
    dsimp only [litDiag]
    rw [hsi]
    norm_num
  have hB : sisBlockB fin3Hypergraph f 1 1 1 j j = -3 := by
    rw [sisBlockB_diag, hsi]
    norm_num
  have hA : ∑ σ' : SISClass (Fin 3) 2,
      sisBlockA fin3Hypergraph f 1 2 σ' ⟨j.1, by simpa using j.2⟩ = 2 := by
    have hs := sum_col_sisBlockA_succ fin3Hypergraph f 1 1 j
    rw [hsi, one_mul] at hs
    exact hs
  have hC : ∑ σ' : SISClass (Fin 3) 0,
      sisBlockC (V := Fin 3) 1 0 σ' ⟨j.1, by simpa using j.2⟩ = 1 := by
    have hc := sum_col_sisBlockC_pred (V := Fin 3) 1 1 j
    norm_num at hc
    exact hc
  refine ⟨?_, ?_⟩
  · rw [hlit, hB]; norm_num
  · rw [hA, hlit, hC]; norm_num

/-- Repaired SIS diagonal block `sisBlockB` with `-τ * N_{SI} - γ * k` satisfies exact
column-sum cancellation across `S^{k+1}`, `S^k`, and `S^{k-1}`. -/
theorem sisBlockB_repaired_colSum {V : Type*} [Fintype V] [DecidableEq V] (H : Hypergraph V)
    (f : ℤ → ℝ) (τ γ : ℝ) (k : ℤ) (σ : SISClass V k) :
    sisBlockB H f τ γ k σ σ = -τ * sisTotalSI H f σ.1 - γ * (k : ℝ) ∧
      (∑ σ' : SISClass V (k + 1),
          sisBlockA H f τ (k + 1) σ' ⟨σ.1, by rw [add_sub_cancel_right]; exact σ.2⟩) +
        (∑ σ' : SISClass V k, sisBlockB H f τ γ k σ' σ) +
        (∑ σ' : SISClass V (k - 1),
          sisBlockC γ (k - 1) σ' ⟨σ.1, by rw [sub_add_cancel]; exact σ.2⟩) = 0 :=
  ⟨sisBlockB_diag H f τ γ k σ, sum_col_sisBlockA_add_B_add_C_eq_zero H f τ γ k σ⟩

/-! ### 3. SISR `R^k` block `N^k`: off-diagonal deactivation vs. diagonal -/

/-- Whenever `β ≠ 0` and a configuration `j ∈ R^k` has at least one infected vertex
(`0 < N_I(j)`), the diagonal entry `N^k_{jj}` differs strictly from the column sum `(e_k N^k)_j`
because `N^k` carries off-diagonal `I → D` deactivation transitions of rate `β`. In particular, a
diagonal-only `N^k` equal to `sisrForwardMatrix` on the diagonal fails column-sum conservation. -/
theorem erratum_sisrBlockN_diag_ne_colSum {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (f : ℤ → ℝ) (τ γ : ℝ) {β : ℝ} (hβ : β ≠ 0) (k : ℤ)
    (j : SISRClassS V k) (hI : 0 < sisrInfectedCount j.1) :
    sisrBlockN H f τ γ β k j j ≠ ∑ i : SISRClassS V k, sisrBlockN H f τ γ β k i j ∧
      (∑ i : SISRClassS V (k + 1),
          sisrBlockM γ (k + 1) i ⟨j.1, by rw [add_sub_cancel_right]; exact j.2⟩) +
        sisrBlockN H f τ γ β k j j +
        (∑ i : SISRClassS V (k - 1),
          sisrBlockL H f τ (k - 1) i ⟨j.1, by rw [sub_add_cancel]; exact j.2⟩) ≠ 0 := by
  have hcol := sum_col_sisrBlockN_eq_diag_add H f τ γ β k j
  have hMNL := sum_col_sisrBlockMNL_eq_zero H f τ γ β k j
  have hNI : (sisrInfectedCount j.1 : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
  have hprod : β * (sisrInfectedCount j.1 : ℝ) ≠ 0 := mul_ne_zero hβ hNI
  constructor
  · intro heq
    rw [← heq] at hcol
    exact hprod (by linarith)
  · intro hzero
    have hdiff : ∑ i : SISRClassS V k, sisrBlockN H f τ γ β k i j =
        sisrBlockN H f τ γ β k j j := by linarith
    exact hprod (by linarith)

/-- Concrete `Fin 3` instantiation showing `N^1_{jj} ≠ (e_1 N^1)_j` (`(e_1 N^1)_j = N^1_{jj} + 1/3`)
under strictly positive `τ = 1`, `γ = 1/2`, `β = 1/3` and `f n = n`. -/
theorem erratum_sisrBlockN_fin3_witness :
    let j : SISRClassS (Fin 3) 1 :=
      ⟨sisrWitnessInitState, by exact_mod_cast sisrSusceptibleCount_witnessInitState⟩
    sisrBlockN sisrWitnessHypergraph sisrWitnessF 1 (1 / 2) (1 / 3) 1 j j ≠
      ∑ i : SISRClassS (Fin 3) 1,
        sisrBlockN sisrWitnessHypergraph sisrWitnessF 1 (1 / 2) (1 / 3) 1 i j := by
  intro j
  have hpos : 0 < sisrInfectedCount j.1 := by
    dsimp only [j]
    rw [sisrInfectedCount_witnessInitState]
    exact Nat.zero_lt_one
  exact (erratum_sisrBlockN_diag_ne_colSum sisrWitnessHypergraph sisrWitnessF 1 (1 / 2)
    (by norm_num) 1 j hpos).1

/-- Verified repair for the `R^k` column-sum identity: retaining off-diagonal `I → D` transitions
in `sisrBlockN` gives `(e_k N^k)_j = -(e_{k+1} M^{k+1})_j - (e_{k-1} L^{k-1})_j`. -/
theorem sisrBlockN_repaired_colSum {V : Type*} [Fintype V] [DecidableEq V] (H : Hypergraph V)
    (f : ℤ → ℝ) (τ γ β : ℝ) (k : ℤ) (j : SISRClassS V k) :
    ∑ i : SISRClassS V k, sisrBlockN H f τ γ β k i j =
      -(∑ i : SISRClassS V (k + 1),
          sisrBlockM γ (k + 1) i ⟨j.1, by rw [add_sub_cancel_right]; exact j.2⟩) -
        (∑ i : SISRClassS V (k - 1),
          sisrBlockL H f τ (k - 1) i ⟨j.1, by rw [sub_add_cancel]; exact j.2⟩) :=
  sum_col_sisrBlockN_eq_neg_sum H f τ γ β k j

/-! ### 4. Stochastic simulation deactivation threshold (`+ exp(-γ δt)` vs. `- exp(-γ δt)`) -/

/-- For every deactivation rate `β ≥ 0`, recovery rate `γ : ℝ`, and time step `δt ≥ 0`, the
printed upper threshold `2 - exp(-β δt) + exp(-γ δt)` strictly exceeds `1`, making it vacuous
for uniform variates `r_i ∈ (0, 1)`. -/
theorem erratum_deactivation_threshold_gt_one {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) {δt : ℝ}
    (hdt : 0 ≤ δt) :
    1 < 2 - Real.exp (-β * δt) + Real.exp (-γ * δt) := by
  have h1 : Real.exp (-β * δt) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : 0 < Real.exp (-γ * δt) := Real.exp_pos _
  linarith

/-- Sharp sign repair: using `2 - exp(-β δt) - exp(-γ δt)` as the upper threshold gives the
exact Poisson deactivation probability `poissonStepProb β δt = 1 - exp(-β δt)` for the interval
width above `1 - exp(-γ δt)`, and stays `≤ 1` whenever `exp(-β δt) + exp(-γ δt) ≥ 1`. -/
theorem deactivation_threshold_repaired (β γ δt : ℝ)
    (hsum : 1 ≤ Real.exp (-β * δt) + Real.exp (-γ * δt)) :
    (2 - Real.exp (-β * δt) - Real.exp (-γ * δt)) - (1 - Real.exp (-γ * δt)) =
        poissonStepProb β δt ∧
      2 - Real.exp (-β * δt) - Real.exp (-γ * δt) ≤ 1 := by
  rw [poissonStepProb_def]
  constructor
  · ring
  · linarith

/-! ### 5. Non-uniqueness of disease-free steady states `(s, 0, N - s)` -/

/-- Counterexample to the steady-state remark claiming `[S] = 0, [D] = N` for all `β, γ > 0`:
in the closed SISR mean-field ODE (including `arctanRate`), every disease-free point
`(s, 0, N - s)` with `s ≠ 0` is an equilibrium with total mass `N` and `[S] = s ≠ 0`. -/
theorem erratum_steadyState_meanField {f : ℝ → ℝ} (hf0 : f 0 = 0) (τ γ : ℝ) {β N : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (dH dW : ℝ) :
    let s : ℝ := N / 2
    sisrMeanFieldRHS f τ γ β N dH dW s 0 (N - s) = (0, 0, 0) ∧
      s + 0 + (N - s) = N ∧ s ≠ 0 ∧ N - s ≠ N := by
  intro s
  have heq := sisrMeanFieldRHS_equilibrium_line hf0 τ γ hβ N dH dW s
  refine ⟨heq.1, heq.2, ?_, ?_⟩
  · dsimp only [s]; linarith
  · dsimp only [s]; linarith

/-- Exact CTMC steady-state counterexample: for any nonempty finite vertex type `V` (including
`Fin 3` with `sisrWitnessHypergraph`), hypergraph `H`, `f` with `f 0 = 0`, and positive rates
`τ, γ, β > 0`, the all-susceptible Dirac distribution `p₀` is stationary
(`sisrForwardMatrix *ᵥ p₀ = 0`, `sisrDist t = p₀`), yet `[S] = N ≠ 0` and `[D] = 0 ≠ N`. -/
theorem erratum_steadyState_exact_ctmc {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) {f : ℤ → ℝ} (hf0 : f 0 = 0) (τ γ β : ℝ) :
    let σ₀ : V → SISRState := fun _ ↦ .S
    let p₀ : (V → SISRState) → ℝ := fun σ ↦ if σ = σ₀ then 1 else 0
    ProbabilityTheory.IsProbDist p₀ ∧
      sisrForwardMatrix H f τ γ β *ᵥ p₀ = 0 ∧
      (∀ t : ℝ, sisrDist H f τ γ β p₀ t = p₀) ∧
      sisrExpectedS p₀ = (Fintype.card V : ℝ) ∧
      sisrExpectedD p₀ = 0 ∧
      sisrExpectedS p₀ ≠ 0 ∧
      sisrExpectedD p₀ ≠ (Fintype.card V : ℝ) := by
  intro σ₀ p₀
  have hp₀ : ProbabilityTheory.IsProbDist p₀ := ProbabilityTheory.isProbDist_ite_eq σ₀
  have hI0 : sisrInfectedCount σ₀ = 0 := by
    rw [sisrInfectedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _; simp [σ₀]
  have hS_eq : sisrSusceptibleCount σ₀ = Fintype.card V := by
    rw [sisrSusceptibleCount_def]
    have hf : Finset.univ.filter (fun v : V ↦ σ₀ v = .S) = Finset.univ := by
      ext v; simp [σ₀]
    rw [hf, Finset.card_univ]
  have hD_eq : sisrDeactivatedCount σ₀ = 0 := by
    rw [sisrDeactivatedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _; simp [σ₀]
  have hcol0 : ∀ σ' : V → SISRState, sisrForwardMatrix H f τ γ β σ' σ₀ = 0 := by
    intro σ'
    by_cases h : σ' = σ₀
    · subst h
      rw [sisrForwardMatrix_diag, hI0, Nat.cast_zero, mul_zero, sub_zero, neg_mul]
      have hSI0 : sisrTotalSI H f σ₀ = 0 := by
        rw [sisrTotalSI_def]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [ite_eq_left_iff.mpr (fun hv ↦ (hv rfl).elim)]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [sisrInfectedInEdge_eq_zero_of_count_zero hI0 e, Int.ofNat_zero, hf0]
      rw [hSI0, mul_zero, neg_zero]
    · rw [sisrForwardMatrix_of_ne H f τ γ β h]
      exact sisrRate_eq_zero_of_infectedCount_zero H hf0 τ γ β hI0 σ'
  have hmul : sisrForwardMatrix H f τ γ β *ᵥ p₀ = 0 := by
    ext σ'
    simp only [Matrix.mulVec, dotProduct, p₀, Pi.zero_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hcol0 σ'
  have hgen : p₀ ᵥ* sisrGenerator H f τ γ β = 0 := by
    ext σ'
    simp only [Matrix.vecMul, dotProduct, p₀, Pi.zero_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simpa [sisrForwardMatrix_apply] using hcol0 σ'
  have hdist : ∀ t : ℝ, sisrDist H f τ γ β p₀ t = p₀ := fun t ↦ by
    rw [sisrDist_def]
    exact Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hgen t
  have hExpS : sisrExpectedS p₀ = (Fintype.card V : ℝ) := by
    simp [sisrExpectedS_def, p₀, hS_eq]
  have hExpD : sisrExpectedD p₀ = 0 := by
    simp [sisrExpectedD_def, p₀, hD_eq]
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨hp₀, hmul, hdist, hExpS, hExpD, ?_, ?_⟩
  · rw [hExpS]; exact hNpos.ne'
  · rw [hExpD]; exact hNpos.ne

end

end Papers.arxiv_2112_15427

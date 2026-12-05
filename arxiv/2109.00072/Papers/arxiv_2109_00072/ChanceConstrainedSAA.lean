module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Peng, Gianpiero Canessa, David Ek,
   Anders Forsgren, "Quasi-Newton methods for minimizing a quadratic function subject to
   uncertainty", arXiv:2109.00072, https://arxiv.org/abs/2109.00072, DOI:
   https://doi.org/10.1007/s10589-025-00661-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2109_00072.LowRankMatrices
public import Papers.arxiv_2109_00072.LowRankReformulation

/-!
# Chance-Constrained Models `(C)` and `(CS)`, Sample Average Approximation `(CSA)`, and Algorithm

Formalization of Subsection 3.1 (`\label{eqn-Bklimmemory_Random}`, `\label{form:mc}` `(C)`,
`lines 661–702`), Subsection 4.1 (`\label{eqn-Bk_Random}`,
`\label{form:ppb-sc}` `(CS)`, `\label{form:csa}` `(CSA)`,
`lines 1072–1209`), and Section 5 (`\label{alg-general}`,
`lines 1246–1276`) of Shen Peng, Gianpiero Canessa, David Ek, and Anders Forsgren, *Quasi-Newton
methods for minimizing a quadratic function subject to uncertainty* (`arXiv:2109.00072`), under
standard Lean axioms.

## Main declarations

- **Random stabilized matrix `(3.4)` & model `(C)`**:
  `randomStabilizedQNMatrix`, `isSymm_randomStabilizedQNMatrix`,
  `posSemidef_randomStabilizedQNMatrix`, `posDef_randomStabilizedQNMatrix`,
  `IsModelCFeasible`, `gradDiffQuality_update_le_sum_sq`,
  `isChanceQNFeasible_of_isModelCFeasible`, `prob_isDescentDir_ge_of_isModelCFeasible`.
- **Low-rank chance-constrained model `(CS)`**:
  `randomShiftedBaseMatrix`, `randomShiftedRankOneMatrix`, `IsModelCSFeasible`,
  `prob_isDescentDir_ge_of_isModelCSFeasible`.
- **Sample Average Approximation `(CSA)` & average recovery**:
  `IsModelCSAFeasible`, `active_scenario_of_isModelCSAFeasible`,
  `isModelCSFeasible_uniformOn_of_isModelCSAFeasible`,
  `z_eq_zero_of_isModelCSAFeasible_of_floor_eq_zero`, `sampleAvgGrad`,
  `toEuclideanLin_shiftedRankOneMatrix_avg_lowRankDir`.
- **General solving algorithm & random test Hessian**:
  `quadraticObj_add_exactStep_avg_lt`, `posDef_gram_add_diagonal`.
- **Concrete `Fin 2` witnesses & erratum counterexample**:
  `exists_finTwo_csa_witness`, `exists_finTwo_csa_rho_mismatch_witness`.

## Source correspondence

Anchored to `sqn.tex`:
- `\label{eqn-Bklimmemory_Random}` (`(3.4)`, `lines 664–667`) & `\label{form:mc}` (`(C)`,
  `lines 679–702`): `randomStabilizedQNMatrix`, `IsModelCFeasible`,
  `isChanceQNFeasible_of_isModelCFeasible`, `prob_isDescentDir_ge_of_isModelCFeasible`.
- `\label{eqn-Bk_Random}` (`(4.6)`), `\label{eqn-barBk_Random}` (`(4.7)`), and `\label{form:ppb-sc}`
  (`(CS)`, `lines 1072–1136`): `randomShiftedBaseMatrix`, `randomShiftedRankOneMatrix`,
  `IsModelCSFeasible`, `prob_isDescentDir_ge_of_isModelCSFeasible`.
- `\label{form:csa}` (`(CSA)`, `lines 1147–1209`), `\label{eqn-rhocsa}` (`(4.8)`), and
  `\label{eqn-pkcsa}` (`(4.9)`): `IsModelCSAFeasible`, `active_scenario_of_isModelCSAFeasible`,
  `isModelCSFeasible_uniformOn_of_isModelCSAFeasible`,
  `z_eq_zero_of_isModelCSAFeasible_of_floor_eq_zero`, `sampleAvgGrad`,
  `toEuclideanLin_shiftedRankOneMatrix_avg_lowRankDir`.
- `\label{alg-general}` (`lines 1246–1270`) & `\label{sec-smallprob}` (`line 1276`):
  `quadraticObj_add_exactStep_avg_lt`, `posDef_gram_add_diagonal`.

## Formalization Notes

In Subsection 4.1 (`sqn.tex` line 1180), equation `\label{eqn-rhocsa}` (`(4.8)`) writes
$\rho_{k-1} = \gamma / (1 + \gamma (\bar{g}_k - g_{k-1})^{\mathsf{T}} \bar{B}_k^{-1}
(\bar{g}_k - g_{k-1}))$, omitting the $\hat{\rho}_{k-1} -$ shift from `\label{eqn-rho}` (`(4.5)`,
line 760). Under `\label{eqn-Bk_Random}`
($B_k = \bar{B}_k + (\rho_{k-1} - \hat{\rho}_{k-1}) u u^{\mathsf{T}}$),
the search-direction formula `\label{eqn-pkcsa}` (`(4.9)`, line 1187) holds for general
$\hat{\rho}_{k-1}$ when $\rho_{k-1} = \mathrm{lowRankRho}\ \bar{B}_k\ u\ \hat{\rho}_{k-1}\ \gamma$
(`toEuclideanLin_shiftedRankOneMatrix_avg_lowRankDir`), whereas omitting $\hat{\rho}_{k-1} -$ fails
when $\hat{\rho}_{k-1} \ne 0$ (`exists_finTwo_csa_rho_mismatch_witness`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open MeasureTheory Optimization

namespace Papers.arxiv_2109_00072

/-! ### 1. Random stabilized matrix `(3.4)` and chance-constrained model `(C)` -/

section ModelC

variable {ι : Type*}

/-- Random stabilized quasi-Newton matrix (`\label{eqn-Bklimmemory_Random}`, `(3.4)`,
`sqn.tex` lines 664--667):
$B_k(\omega) = \tilde{V}_k(\omega) + \sum_{i=0}^{k-2} \rho_i (g_{i+1}-g_i)(g_{i+1}-g_i)^{\mathsf{T}}
+ \rho_{k-1} (\tilde{g}_k(\omega) - g_{k-1})(\tilde{g}_k(\omega) - g_{k-1})^{\mathsf{T}}$. -/
noncomputable def randomStabilizedQNMatrix {Ω : Type*} (V_tilde : Ω → Matrix ι ι ℝ)
    (g : ℕ → EuclideanSpace ℝ ι) (g_tilde : Ω → EuclideanSpace ℝ ι)
    (ρ : ℕ → ℝ) (k : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  match k with
  | 0 => V_tilde ω
  | m + 1 =>
      V_tilde ω +
        (∑ i ∈ Finset.range m, ρ i • outerProd (g (i + 1) - g i) (g (i + 1) - g i)) +
        ρ m • outerProd (g_tilde ω - g m) (g_tilde ω - g m)

@[simp, grind =]
theorem randomStabilizedQNMatrix_zero {Ω : Type*} (V_tilde : Ω → Matrix ι ι ℝ)
    (g : ℕ → EuclideanSpace ℝ ι) (g_tilde : Ω → EuclideanSpace ℝ ι)
    (ρ : ℕ → ℝ) (ω : Ω) :
    randomStabilizedQNMatrix V_tilde g g_tilde ρ 0 ω = V_tilde ω := rfl

@[simp, grind =]
theorem randomStabilizedQNMatrix_succ {Ω : Type*} (V_tilde : Ω → Matrix ι ι ℝ)
    (g : ℕ → EuclideanSpace ℝ ι) (g_tilde : Ω → EuclideanSpace ℝ ι)
    (ρ : ℕ → ℝ) (m : ℕ) (ω : Ω) :
    randomStabilizedQNMatrix V_tilde g g_tilde ρ (m + 1) ω =
      V_tilde ω +
        (∑ i ∈ Finset.range m, ρ i • outerProd (g (i + 1) - g i) (g (i + 1) - g i)) +
        ρ m • outerProd (g_tilde ω - g m) (g_tilde ω - g m) := rfl

/-- Sample-wise identification of `randomStabilizedQNMatrix` with `stabilizedQNMatrix` on
`Function.update g k (g_tilde ω)` for `1 ≤ k`. -/
theorem randomStabilizedQNMatrix_eq_stabilizedQNMatrix {Ω : Type*}
    (V_tilde : Ω → Matrix ι ι ℝ) (g : ℕ → EuclideanSpace ℝ ι)
    (g_tilde : Ω → EuclideanSpace ℝ ι) (ρ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    randomStabilizedQNMatrix V_tilde g g_tilde ρ k ω =
      stabilizedQNMatrix (V_tilde ω) (Function.update g k (g_tilde ω)) ρ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [randomStabilizedQNMatrix_succ, stabilizedQNMatrix_def, Finset.sum_range_succ, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · rw [Function.update_self, Function.update_of_ne (by omega)]

/-- Symmetry preservation for `randomStabilizedQNMatrix`. -/
theorem isSymm_randomStabilizedQNMatrix {Ω : Type*} {V_tilde : Ω → Matrix ι ι ℝ}
    (hV : ∀ ω, (V_tilde ω).IsSymm) (g : ℕ → EuclideanSpace ℝ ι)
    (g_tilde : Ω → EuclideanSpace ℝ ι) (ρ : ℕ → ℝ) (k : ℕ) (ω : Ω) :
    (randomStabilizedQNMatrix V_tilde g g_tilde ρ k ω).IsSymm := by
  cases k with
  | zero => exact hV ω
  | succ m =>
    rw [randomStabilizedQNMatrix_eq_stabilizedQNMatrix V_tilde g g_tilde ρ (Nat.succ_pos m) ω]
    exact isSymm_stabilizedQNMatrix (hV ω) _ ρ (m + 1)

/-- Positive semidefiniteness preservation for `randomStabilizedQNMatrix` when `0 ≤ ρ i`. -/
theorem posSemidef_randomStabilizedQNMatrix {Ω : Type*} {V_tilde : Ω → Matrix ι ι ℝ}
    (hV : ∀ ω, (V_tilde ω).PosSemidef) (g : ℕ → EuclideanSpace ℝ ι)
    (g_tilde : Ω → EuclideanSpace ℝ ι) {ρ : ℕ → ℝ} {k : ℕ}
    (hρ : ∀ i < k, 0 ≤ ρ i) (ω : Ω) :
    (randomStabilizedQNMatrix V_tilde g g_tilde ρ k ω).PosSemidef := by
  cases k with
  | zero => exact hV ω
  | succ m =>
    rw [randomStabilizedQNMatrix_eq_stabilizedQNMatrix V_tilde g g_tilde ρ (Nat.succ_pos m) ω]
    exact posSemidef_stabilizedQNMatrix (hV ω) _ hρ

/-- Positive definiteness preservation for `randomStabilizedQNMatrix` when `V_tilde ω` is SPD. -/
theorem posDef_randomStabilizedQNMatrix {Ω : Type*} {V_tilde : Ω → Matrix ι ι ℝ}
    (hV : ∀ ω, (V_tilde ω).PosDef) (g : ℕ → EuclideanSpace ℝ ι)
    (g_tilde : Ω → EuclideanSpace ℝ ι) {ρ : ℕ → ℝ} {k : ℕ}
    (hρ : ∀ i < k, 0 ≤ ρ i) (ω : Ω) :
    (randomStabilizedQNMatrix V_tilde g g_tilde ρ k ω).PosDef := by
  cases k with
  | zero => exact hV ω
  | succ m =>
    rw [randomStabilizedQNMatrix_eq_stabilizedQNMatrix V_tilde g g_tilde ρ (Nat.succ_pos m) ω]
    exact posDef_stabilizedQNMatrix_of_posDef (hV ω) _ hρ

variable [Fintype ι] [DecidableEq ι]

/-- Feasibility predicate for the chance-constrained quasi-Newton model `(C)` (`\label{form:mc}`,
`sqn.tex` lines 679--693). -/
def IsModelCFeasible {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V_tilde : Ω → Matrix ι ι ℝ) (g : ℕ → EuclideanSpace ℝ ι)
    (g_tilde : Ω → EuclideanSpace ℝ ι) (k : ℕ) (β : ℝ) (t : ℕ → ℝ) (ρ : ℕ → ℝ)
    (p_k : Ω → EuclideanSpace ℝ ι) : Prop :=
  1 - β ≤ μ.real {ω |
    (∀ i < k - 1, |⟪g (i + 1) - g i, p_k ω⟫_ℝ| ≤ t i) ∧
    (1 ≤ k → |⟪g_tilde ω - g (k - 1), p_k ω⟫_ℝ| ≤ t (k - 1)) ∧
    (randomStabilizedQNMatrix V_tilde g g_tilde ρ k ω).toEuclideanLin (p_k ω) = -(g_tilde ω) ∧
    (randomStabilizedQNMatrix V_tilde g g_tilde ρ k ω).PosDef}

/-- Definitional unfolding of `IsModelCFeasible`. -/
theorem isModelCFeasible_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V_tilde : Ω → Matrix ι ι ℝ) (g : ℕ → EuclideanSpace ℝ ι)
    (g_tilde : Ω → EuclideanSpace ℝ ι) (k : ℕ) (β : ℝ) (t : ℕ → ℝ) (ρ : ℕ → ℝ)
    (p_k : Ω → EuclideanSpace ℝ ι) :
    IsModelCFeasible μ V_tilde g g_tilde k β t ρ p_k =
      (1 - β ≤ μ.real {ω |
        (∀ i < k - 1, |⟪g (i + 1) - g i, p_k ω⟫_ℝ| ≤ t i) ∧
        (1 ≤ k → |⟪g_tilde ω - g (k - 1), p_k ω⟫_ℝ| ≤ t (k - 1)) ∧
        (randomStabilizedQNMatrix V_tilde g g_tilde ρ k ω).toEuclideanLin (p_k ω) = -(g_tilde ω) ∧
        (randomStabilizedQNMatrix V_tilde g g_tilde ρ k ω).PosDef}) := rfl

omit [DecidableEq ι] in
/-- Epigraph bound: $-t_i \le \langle g_{i+1} - g_i, p \rangle \le t_i$ for $0 \le i \le k - 1$
implies $r_k(p) \le \sum_{i=0}^{k-1} t_i^2$ (`\label{form:mc}`, `sqn.tex` lines 681--686). -/
theorem gradDiffQuality_update_le_sum_sq {g : ℕ → EuclideanSpace ℝ ι}
    {g_tilde p : EuclideanSpace ℝ ι} {k : ℕ} (hk : 1 ≤ k) {t : ℕ → ℝ}
    (hpast : ∀ i < k - 1, |⟪g (i + 1) - g i, p⟫_ℝ| ≤ t i)
    (hlast : |⟪g_tilde - g (k - 1), p⟫_ℝ| ≤ t (k - 1)) :
    gradDiffQuality (Function.update g k g_tilde) k p ≤ ∑ i ∈ Finset.range k, t i ^ 2 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [gradDiffQuality_def, Finset.sum_range_succ, Finset.sum_range_succ]
  refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) ?_
  · have him : i < m := Finset.mem_range.mp hi
    have habs : |⟪g (i + 1) - g i, p⟫_ℝ| ≤ t i := hpast i him
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    nlinarith [sq_abs ⟪g (i + 1) - g i, p⟫_ℝ, abs_nonneg ⟪g (i + 1) - g i, p⟫_ℝ]
  · have habs : |⟪g_tilde - g m, p⟫_ℝ| ≤ t m := by simpa using hlast
    rw [Function.update_self, Function.update_of_ne (by omega)]
    nlinarith [sq_abs ⟪g_tilde - g m, p⟫_ℝ, abs_nonneg ⟪g_tilde - g m, p⟫_ℝ]

/-- Epigraph-to-quadratic-quality reduction for model `(C)`: for `1 ≤ k`,
every feasible solution of `(C)` satisfies `IsChanceQNFeasible` with objective bound
$\sum_{i=0}^{k-1} t_i^2$. -/
theorem isChanceQNFeasible_of_isModelCFeasible {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {V_tilde : Ω → Matrix ι ι ℝ}
    {g : ℕ → EuclideanSpace ℝ ι} {g_tilde : Ω → EuclideanSpace ℝ ι}
    {k : ℕ} (hk : 1 ≤ k) {β : ℝ} {t : ℕ → ℝ} {ρ : ℕ → ℝ}
    {p_k : Ω → EuclideanSpace ℝ ι}
    (hC : IsModelCFeasible μ V_tilde g g_tilde k β t ρ p_k) :
    IsChanceQNFeasible μ (fun _ ↦ ∑ i ∈ Finset.range k, t i ^ 2) g_tilde β
      (∑ i ∈ Finset.range k, t i ^ 2) p_k
      (randomStabilizedQNMatrix V_tilde g g_tilde ρ k) ∧
    ∀ ω, (∀ i < k - 1, |⟪g (i + 1) - g i, p_k ω⟫_ℝ| ≤ t i) →
      |⟪g_tilde ω - g (k - 1), p_k ω⟫_ℝ| ≤ t (k - 1) →
      gradDiffQuality (Function.update g k (g_tilde ω)) k (p_k ω) ≤
        ∑ i ∈ Finset.range k, t i ^ 2 :=
  ⟨le_trans hC (measureReal_mono fun _ ⟨_, _, hsys, hpd⟩ ↦ ⟨le_rfl, hsys, hpd⟩),
    fun _ hpast hlast ↦ gradDiffQuality_update_le_sum_sq hk hpast hlast⟩

/-- **Probabilistic descent guarantee for model `(C)`** (`\label{form:mc}`, `sqn.tex`
`lines 701–702`): under the noise-threshold probability bound `1 - α`, any feasible direction of
`(C)` is a descent direction for the true gradient `g_bar` with probability at least
`max (1 - α - β) 0`. -/
theorem prob_isDescentDir_ge_of_isModelCFeasible {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V_tilde : Ω → Matrix ι ι ℝ}
    {g : ℕ → EuclideanSpace ℝ ι} {g_bar : EuclideanSpace ℝ ι}
    {ε_tilde p_k : Ω → EuclideanSpace ℝ ι} {k : ℕ} {α β : ℝ} {t : ℕ → ℝ} {ρ : ℕ → ℝ}
    (hε : Measurable ε_tilde)
    (hB : Measurable (randomStabilizedQNMatrix V_tilde g (fun ω ↦ g_bar + ε_tilde ω) ρ k))
    (hC : IsModelCFeasible μ V_tilde g (fun ω ↦ g_bar + ε_tilde ω) k β t ρ p_k)
    (hnoise : 1 - α ≤ μ.real {ω |
      ‖ε_tilde ω‖ < quasiNewtonNoiseBound
        (randomStabilizedQNMatrix V_tilde g (fun ω ↦ g_bar + ε_tilde ω) ρ k ω)
        (g_bar + ε_tilde ω)}) :
    max (1 - α - β) 0 ≤ μ.real {ω | IsDescentDir g_bar (p_k ω)} := by
  let B_k := randomStabilizedQNMatrix V_tilde g (fun ω ↦ g_bar + ε_tilde ω) ρ k
  have hcc : IsChanceQNFeasible μ (fun _ ↦ 0) (fun ω ↦ g_bar + ε_tilde ω) β 0 p_k B_k :=
    le_trans hC (measureReal_mono fun ω ⟨_, _, hsys, hpd⟩ ↦ ⟨le_rfl, hsys, hpd⟩)
  exact prob_isDescentDir_ge_of_isChanceQNFeasible hε hB hcc hnoise

end ModelC

/-! ### 2. Low-rank chance-constrained model `(CS)` -/

section ModelCSBase

variable {ι : Type*}

/-- Random secant-shifted base matrix $\tilde{B}_k(\omega) = V_k + \hat{\rho}_{k-1}
(\tilde{g}_k(\omega) - g_{k-1})(\tilde{g}_k(\omega) - g_{k-1})^{\mathsf{T}}$
(`\label{eqn-barBk_Random}`, `(4.7)`). -/
noncomputable def randomShiftedBaseMatrix {Ω : Type*} (V : Matrix ι ι ℝ)
    (g_prev : EuclideanSpace ℝ ι) (g_tilde : Ω → EuclideanSpace ℝ ι)
    (ρ_hat : ℝ) (ω : Ω) : Matrix ι ι ℝ :=
  V + ρ_hat • outerProd (g_tilde ω - g_prev) (g_tilde ω - g_prev)

/-- Definitional unfolding of `randomShiftedBaseMatrix`. -/
theorem randomShiftedBaseMatrix_def {Ω : Type*} (V : Matrix ι ι ℝ)
    (g_prev : EuclideanSpace ℝ ι) (g_tilde : Ω → EuclideanSpace ℝ ι)
    (ρ_hat : ℝ) (ω : Ω) :
    randomShiftedBaseMatrix V g_prev g_tilde ρ_hat ω =
      V + ρ_hat • outerProd (g_tilde ω - g_prev) (g_tilde ω - g_prev) := rfl

/-- Random rank-one shifted quasi-Newton matrix (`\label{eqn-Bk_Random}`, `(4.6)`). -/
noncomputable def randomShiftedRankOneMatrix {Ω : Type*} (V : Matrix ι ι ℝ)
    (g_prev : EuclideanSpace ℝ ι) (g_tilde : Ω → EuclideanSpace ℝ ι)
    (ρ_hat ρ : ℝ) (ω : Ω) : Matrix ι ι ℝ :=
  shiftedRankOneMatrix (randomShiftedBaseMatrix V g_prev g_tilde ρ_hat ω)
    (g_tilde ω - g_prev) ρ_hat ρ

/-- Shift cancellation identity `(4.6)`--`(4.7)`. -/
theorem randomShiftedRankOneMatrix_eq_add_outerProd {Ω : Type*} (V : Matrix ι ι ℝ)
    (g_prev : EuclideanSpace ℝ ι) (g_tilde : Ω → EuclideanSpace ℝ ι)
    (ρ_hat ρ : ℝ) (ω : Ω) :
    randomShiftedRankOneMatrix V g_prev g_tilde ρ_hat ρ ω =
      V + ρ • outerProd (g_tilde ω - g_prev) (g_tilde ω - g_prev) :=
  shiftedRankOneMatrix_add_outerProd V (g_tilde ω - g_prev) ρ_hat ρ

end ModelCSBase

section ModelCS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Feasibility predicate for the low-rank chance-constrained model `(CS)` (`\label{form:ppb-sc}`,
`sqn.tex` lines 1091--1108). -/
def IsModelCSFeasible {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V : Matrix ι ι ℝ) (g : ℕ → EuclideanSpace ℝ ι)
    (g_tilde : Ω → EuclideanSpace ℝ ι) (k : ℕ) (ρ_hat β γ : ℝ)
    (t : ℕ → ℝ) (p_k : Ω → EuclideanSpace ℝ ι) : Prop :=
  1 - β ≤ μ.real {ω |
    let B_tilde := randomShiftedBaseMatrix V (g (k - 1)) g_tilde ρ_hat ω
    let u := g_tilde ω - g (k - 1)
    (∀ i < k - 1, |⟪g (i + 1) - g i, p_k ω⟫_ℝ| ≤ t i) ∧
    (1 ≤ k → |⟪u, p_k ω⟫_ℝ| ≤ t (k - 1)) ∧
    p_k ω = lowRankDir B_tilde u (g_tilde ω) γ ∧
    -1 / ⟪u, B_tilde⁻¹.toEuclideanLin u⟫_ℝ < γ}

/-- Definitional unfolding of `IsModelCSFeasible`. -/
theorem isModelCSFeasible_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V : Matrix ι ι ℝ) (g : ℕ → EuclideanSpace ℝ ι)
    (g_tilde : Ω → EuclideanSpace ℝ ι) (k : ℕ) (ρ_hat β γ : ℝ)
    (t : ℕ → ℝ) (p_k : Ω → EuclideanSpace ℝ ι) :
    IsModelCSFeasible μ V g g_tilde k ρ_hat β γ t p_k =
      (1 - β ≤ μ.real {ω |
        let B_tilde := randomShiftedBaseMatrix V (g (k - 1)) g_tilde ρ_hat ω
        let u := g_tilde ω - g (k - 1)
        (∀ i < k - 1, |⟪g (i + 1) - g i, p_k ω⟫_ℝ| ≤ t i) ∧
        (1 ≤ k → |⟪u, p_k ω⟫_ℝ| ≤ t (k - 1)) ∧
        p_k ω = lowRankDir B_tilde u (g_tilde ω) γ ∧
        -1 / ⟪u, B_tilde⁻¹.toEuclideanLin u⟫_ℝ < γ}) := rfl

private lemma inner_posDef_pos_cs {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) : 0 < ⟪u, A.toEuclideanLin u⟫_ℝ := by
  rw [PiLp.inner_apply]
  have hdot : 0 < u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) :=
    hA.dotProduct_mulVec_pos fun h ↦ hu (WithLp.ofLp_injective 2 h)
  simpa only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm, star_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hdot

/-- **Probabilistic descent guarantee for model `(CS)`** (`\label{form:ppb-sc}`, `sqn.tex`
`lines 1129–1135`): when `randomShiftedBaseMatrix` is positive definite and `u ω ≠ 0`, any
feasible solution of `(CS)` produces a descent direction for `g_bar` with probability at least
`max (1 - α - β) 0`. -/
theorem prob_isDescentDir_ge_of_isModelCSFeasible {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Matrix ι ι ℝ}
    {g : ℕ → EuclideanSpace ℝ ι} {g_bar : EuclideanSpace ℝ ι}
    {ε_tilde p_k : Ω → EuclideanSpace ℝ ι} {k : ℕ} {ρ_hat α β γ : ℝ} {t : ℕ → ℝ}
    (hε : Measurable ε_tilde)
    (hB_pd : ∀ ω, (randomShiftedBaseMatrix V (g (k - 1)) (fun ω' ↦ g_bar + ε_tilde ω')
      ρ_hat ω).PosDef)
    (hu_ne : ∀ ω, (g_bar + ε_tilde ω) - g (k - 1) ≠ 0)
    (hB_meas : Measurable (fun ω ↦
      let g_k := g_bar + ε_tilde ω
      let B_tilde := randomShiftedBaseMatrix V (g (k - 1)) (fun ω' ↦ g_bar + ε_tilde ω') ρ_hat ω
      let u := g_k - g (k - 1)
      shiftedRankOneMatrix B_tilde u ρ_hat (lowRankRho B_tilde u ρ_hat γ)))
    (hCS : IsModelCSFeasible μ V g (fun ω ↦ g_bar + ε_tilde ω) k ρ_hat β γ t p_k)
    (hnoise : 1 - α ≤ μ.real {ω |
      let g_k := g_bar + ε_tilde ω
      let B_tilde := randomShiftedBaseMatrix V (g (k - 1)) (fun ω' ↦ g_bar + ε_tilde ω') ρ_hat ω
      let u := g_k - g (k - 1)
      let B_k := shiftedRankOneMatrix B_tilde u ρ_hat (lowRankRho B_tilde u ρ_hat γ)
      ‖ε_tilde ω‖ < quasiNewtonNoiseBound B_k g_k}) :
    max (1 - α - β) 0 ≤ μ.real {ω | IsDescentDir g_bar (p_k ω)} := by
  let g_tilde := fun ω ↦ g_bar + ε_tilde ω
  let B_k := fun ω ↦
    let B_tilde := randomShiftedBaseMatrix V (g (k - 1)) g_tilde ρ_hat ω
    let u := g_tilde ω - g (k - 1)
    shiftedRankOneMatrix B_tilde u ρ_hat (lowRankRho B_tilde u ρ_hat γ)
  have hcc : IsChanceQNFeasible μ (fun _ ↦ 0) g_tilde β 0 p_k B_k := by
    rw [isChanceQNFeasible_iff]
    refine le_trans hCS (measureReal_mono fun ω ⟨_, _, hp_eq, hγ_lt⟩ ↦ ?_)
    dsimp only at hp_eq hγ_lt
    have hmul := (div_lt_iff₀ (inner_posDef_pos_cs (hB_pd ω).inv (hu_ne ω))).mp hγ_lt
    refine ⟨le_rfl, ?_, posDef_shiftedRankOneMatrix_lowRankRho_of_lt (hB_pd ω) (hu_ne ω)
      ρ_hat hγ_lt⟩
    dsimp only [B_k]
    rw [hp_eq]
    exact toEuclideanLin_shiftedRankOneMatrix_lowRankRho_lowRankDir (hB_pd ω) (g_tilde ω) ρ_hat
      (by linarith)
  exact prob_isDescentDir_ge_of_isChanceQNFeasible hε hB_meas hcc hnoise

end ModelCS

/-! ### 3. Sample Average Approximation `(CSA)` and average recovery -/

section ModelCSA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Feasibility predicate for the deterministic Sample Average Approximation model `(CSA)`
(`\label{form:csa}`, `sqn.tex` lines 1153--1174). -/
def IsModelCSAFeasible {Ω : Type*} [Fintype Ω] (V : Matrix ι ι ℝ)
    (g : ℕ → EuclideanSpace ℝ ι) (g_tilde : Ω → EuclideanSpace ℝ ι)
    (k K : ℕ) (ρ_hat β M δ γ : ℝ) (t : ℕ → ℝ)
    (p_k : Ω → EuclideanSpace ℝ ι) (z : Ω → ℕ) : Prop :=
  (∀ ω : Ω,
    let B_tilde := randomShiftedBaseMatrix V (g (k - 1)) g_tilde ρ_hat ω
    let u := g_tilde ω - g (k - 1)
    (∀ i ∈ Finset.Ico (k - K) (k - 1),
      -t i - M * (z ω : ℝ) ≤ ⟪g (i + 1) - g i, p_k ω⟫_ℝ ∧
        ⟪g (i + 1) - g i, p_k ω⟫_ℝ ≤ t i + M * (z ω : ℝ)) ∧
    (1 ≤ k →
      -t (k - 1) - M * (z ω : ℝ) ≤ ⟪u, p_k ω⟫_ℝ ∧
        ⟪u, p_k ω⟫_ℝ ≤ t (k - 1) + M * (z ω : ℝ)) ∧
    p_k ω = lowRankDir B_tilde u (g_tilde ω) γ ∧
    -1 / ⟪u, B_tilde⁻¹.toEuclideanLin u⟫_ℝ + δ ≤ γ + M * (z ω : ℝ)) ∧
  (∑ ω : Ω, z ω) ≤ Nat.floor ((Fintype.card Ω : ℝ) * β) ∧
  ∀ ω : Ω, z ω = 0 ∨ z ω = 1

/-- Active-scenario constraint satisfaction (`z ω = 0`) in `(CSA)`. -/
theorem active_scenario_of_isModelCSAFeasible {Ω : Type*} [Fintype Ω]
    {V : Matrix ι ι ℝ} {g : ℕ → EuclideanSpace ℝ ι} {g_tilde : Ω → EuclideanSpace ℝ ι}
    {k K : ℕ} {ρ_hat β M δ γ : ℝ} {t : ℕ → ℝ}
    {p_k : Ω → EuclideanSpace ℝ ι} {z : Ω → ℕ}
    (hCSA : IsModelCSAFeasible V g g_tilde k K ρ_hat β M δ γ t p_k z)
    (hδ : 0 < δ) {ω : Ω} (hz : z ω = 0) :
    let B_tilde := randomShiftedBaseMatrix V (g (k - 1)) g_tilde ρ_hat ω
    let u := g_tilde ω - g (k - 1)
    (∀ i ∈ Finset.Ico (k - K) (k - 1), |⟪g (i + 1) - g i, p_k ω⟫_ℝ| ≤ t i) ∧
    (1 ≤ k → |⟪u, p_k ω⟫_ℝ| ≤ t (k - 1)) ∧
    p_k ω = lowRankDir B_tilde u (g_tilde ω) γ ∧
    -1 / ⟪u, B_tilde⁻¹.toEuclideanLin u⟫_ℝ < γ := by
  obtain ⟨hpast, hlast, hp_eq, hγ_ge⟩ := hCSA.1 ω
  simp only [hz, Nat.cast_zero, mul_zero, sub_zero, add_zero] at hpast hlast hγ_ge
  refine ⟨fun i hi ↦ abs_le.mpr (hpast i hi), fun hk ↦ abs_le.mpr (hlast hk), hp_eq, ?_⟩
  linarith

/-- **Empirical chance-constraint theorem for `(CSA)`** (`\label{form:csa}`, `sqn.tex`
`lines 1151–1174`): for `0 ≤ β`, `0 < δ`, and full history window `k ≤ K`, any feasible
solution of `(CSA)` satisfies `(CS)` (`IsModelCSFeasible`) under the uniform sample probability
measure `ProbabilityTheory.uniformOn Set.univ`. -/
theorem isModelCSFeasible_uniformOn_of_isModelCSAFeasible {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {V : Matrix ι ι ℝ} {g : ℕ → EuclideanSpace ℝ ι} {g_tilde : Ω → EuclideanSpace ℝ ι}
    {k K : ℕ} (hK : k ≤ K) {ρ_hat β M δ γ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    {t : ℕ → ℝ} {p_k : Ω → EuclideanSpace ℝ ι} {z : Ω → ℕ}
    (hCSA : IsModelCSAFeasible V g g_tilde k K ρ_hat β M δ γ t p_k z) :
    IsModelCSFeasible (ProbabilityTheory.uniformOn (Set.univ : Set Ω))
      V g g_tilde k ρ_hat β γ t p_k := by
  classical
  rw [isModelCSFeasible_def]
  let E : Set Ω := {ω |
    let B_tilde := randomShiftedBaseMatrix V (g (k - 1)) g_tilde ρ_hat ω
    let u := g_tilde ω - g (k - 1)
    (∀ i < k - 1, |⟪g (i + 1) - g i, p_k ω⟫_ℝ| ≤ t i) ∧
    (1 ≤ k → |⟪u, p_k ω⟫_ℝ| ≤ t (k - 1)) ∧
    p_k ω = lowRankDir B_tilde u (g_tilde ω) γ ∧
    -1 / ⟪u, B_tilde⁻¹.toEuclideanLin u⟫_ℝ < γ}
  let A : Finset Ω := Finset.univ.filter fun ω ↦ z ω = 0
  have hsub : (A : Set Ω) ⊆ E := by
    intro ω hω
    have hz : z ω = 0 := (Finset.mem_filter.mp hω).2
    obtain ⟨hpast, hlast, hp_eq, hγ_lt⟩ := active_scenario_of_isModelCSAFeasible hCSA hδ hz
    refine ⟨fun i hi ↦ hpast i (Finset.mem_Ico.mpr ⟨by omega, hi⟩), hlast, hp_eq, hγ_lt⟩
  have hS_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hpart : A.card + (Finset.univ.filter fun ω ↦ z ω ≠ 0).card = Fintype.card Ω := by
    have hdisj : Disjoint A (Finset.univ.filter fun ω ↦ z ω ≠ 0) :=
      Finset.disjoint_filter.mpr fun _ _ h0 hne ↦ hne h0
    have hunion : A ∪ (Finset.univ.filter fun ω ↦ z ω ≠ 0) = Finset.univ := by
      ext ω
      simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact eq_or_ne (z ω) 0
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsum_ge : (Finset.univ.filter fun ω ↦ z ω ≠ 0).card ≤ ∑ ω : Ω, z ω := by
    calc (Finset.univ.filter fun ω ↦ z ω ≠ 0).card
        = ∑ _ ∈ Finset.univ.filter (fun ω ↦ z ω ≠ 0), 1 := by simp
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ z ω ≠ 0), z ω := by
          refine Finset.sum_le_sum fun ω hω ↦ ?_
          have hne : z ω ≠ 0 := (Finset.mem_filter.mp hω).2
          rcases hCSA.2.2 ω with h0 | h1
          · exact absurd h0 hne
          · omega
      _ ≤ ∑ ω : Ω, z ω := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hfloor_le : ((∑ ω : Ω, z ω : ℕ) : ℝ) ≤ (Fintype.card Ω : ℝ) * β :=
    le_trans (Nat.cast_le.mpr hCSA.2.1) (Nat.floor_le (mul_nonneg hS_pos.le hβ))
  have hcard_ge : (1 - β) * (Fintype.card Ω : ℝ) ≤ (A.card : ℝ) := by
    have hcast : (A.card : ℝ) + ((Finset.univ.filter fun ω ↦ z ω ≠ 0).card : ℝ) =
        (Fintype.card Ω : ℝ) := by exact_mod_cast hpart
    have hsum_cast : ((Finset.univ.filter fun ω ↦ z ω ≠ 0).card : ℝ) ≤
        ((∑ ω : Ω, z ω : ℕ) : ℝ) := Nat.cast_le.mpr hsum_ge
    nlinarith
  have hunif : (ProbabilityTheory.uniformOn (Set.univ : Set Ω)).real (A : Set Ω) =
      (A.card : ℝ) / (Fintype.card Ω : ℝ) := by
    rw [Measure.real, ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  calc 1 - β
      ≤ (A.card : ℝ) / (Fintype.card Ω : ℝ) := (le_div_iff₀ hS_pos).mpr hcard_ge
    _ = (ProbabilityTheory.uniformOn (Set.univ : Set Ω)).real (A : Set Ω) := hunif.symm
    _ ≤ (ProbabilityTheory.uniformOn (Set.univ : Set Ω)).real E := measureReal_mono hsub

/-- **Scenario-approach reduction (`\beta = 0`)** (`sqn.tex` lines 1207--1209): whenever
$\lfloor S \beta \rfloor = 0$ (in particular when $\beta = 0$), every binary variable $z_\omega$
in `(CSA)` vanishes identically (`z ω = 0`). -/
theorem z_eq_zero_of_isModelCSAFeasible_of_floor_eq_zero {Ω : Type*} [Fintype Ω]
    {V : Matrix ι ι ℝ} {g : ℕ → EuclideanSpace ℝ ι} {g_tilde : Ω → EuclideanSpace ℝ ι}
    {k K : ℕ} {ρ_hat β M δ γ : ℝ} {t : ℕ → ℝ}
    {p_k : Ω → EuclideanSpace ℝ ι} {z : Ω → ℕ}
    (hCSA : IsModelCSAFeasible V g g_tilde k K ρ_hat β M δ γ t p_k z)
    (hfloor : Nat.floor ((Fintype.card Ω : ℝ) * β) = 0) (ω : Ω) :
    z ω = 0 := by
  have hsum0 : ∑ ω' : Ω, z ω' = 0 := Nat.eq_zero_of_le_zero (hfloor ▸ hCSA.2.1)
  exact (Finset.sum_eq_zero_iff.mp hsum0) ω (Finset.mem_univ ω)

/-- Sample-averaged gradient $\bar{g}_k = \frac{1}{S} \sum_{\omega \in \Omega} \tilde{g}_{k\omega}$
(`sqn.tex` line 1182). -/
noncomputable def sampleAvgGrad {Ω : Type*} [Fintype Ω]
    (g_tilde : Ω → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((Fintype.card Ω : ℝ)⁻¹) • ∑ ω : Ω, g_tilde ω

/-- **Gradient-average search-direction recovery** (`\label{eqn-pkcsa}`, `(4.9)`, `sqn.tex`
`lines 1184–1191`): for $\bar{B}_k = V_k + \hat{\rho}_{k-1}(\bar{g}_k - g_{k-1})
(\bar{g}_k - g_{k-1})^{\mathsf{T}} \succ 0$ and $\gamma > -1 / \langle \bar{g}_k - g_{k-1},
\bar{B}_k^{-1}(\bar{g}_k - g_{k-1}) \rangle$, setting
$\rho_{k-1} = \mathrm{lowRankRho}\ \bar{B}_k\ (\bar{g}_k - g_{k-1})\ \hat{\rho}_{k-1}\ \gamma$
gives $B_k \succ 0$ and $B_k p_k = -\bar{g}_k$ for
$p_k = \mathrm{lowRankDir}\ \bar{B}_k\ (\bar{g}_k - g_{k-1})\ \bar{g}_k\ \gamma$. -/
theorem toEuclideanLin_shiftedRankOneMatrix_avg_lowRankDir
    {V : Matrix ι ι ℝ} {g_prev g_bar : EuclideanSpace ℝ ι} {ρ_hat γ : ℝ}
    (hB_bar : (V + ρ_hat • outerProd (g_bar - g_prev) (g_bar - g_prev)).PosDef)
    (hu : g_bar - g_prev ≠ 0)
    (hγ : -1 / ⟪g_bar - g_prev,
      (V + ρ_hat • outerProd (g_bar - g_prev) (g_bar - g_prev))⁻¹.toEuclideanLin
        (g_bar - g_prev)⟫_ℝ < γ) :
    let B_bar := V + ρ_hat • outerProd (g_bar - g_prev) (g_bar - g_prev)
    let u := g_bar - g_prev
    let ρ := lowRankRho B_bar u ρ_hat γ
    let B_k := shiftedRankOneMatrix B_bar u ρ_hat ρ
    let p_k := lowRankDir B_bar u g_bar γ
    B_k.PosDef ∧ B_k.toEuclideanLin p_k = -g_bar := by
  intro B_bar u ρ B_k p_k
  have hmul := (div_lt_iff₀ (inner_posDef_pos_cs hB_bar.inv hu)).mp hγ
  exact ⟨posDef_shiftedRankOneMatrix_lowRankRho_of_lt hB_bar hu ρ_hat hγ,
    toEuclideanLin_shiftedRankOneMatrix_lowRankRho_lowRankDir hB_bar g_bar ρ_hat (by linarith)⟩

end ModelCSA

/-! ### 4. General solving algorithm and random test Hessian -/

section AlgorithmAndTestProblems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Random test-problem Hessian positive definiteness** (`\label{sec-smallprob}`, `sqn.tex`
`line 1276`): for any matrix $Q$, $\epsilon > 0$, and positive diagonal entries $u_i > 0$, the
perturbed Gram matrix $H = Q^{\mathsf{T}} Q + \epsilon \mathrm{diag}(u)$ is symmetric
positive definite. -/
theorem posDef_gram_add_diagonal (Q : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    (Qᵀ * Q + ε • Matrix.diagonal u).PosDef := by
  have hQ_psd : (Qᵀ * Q).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Q
  have hD_pd : (ε • Matrix.diagonal u).PosDef := by
    rw [show ε • Matrix.diagonal u = Matrix.diagonal (fun i ↦ ε * u i) by
      ext i j; simp [Matrix.diagonal]]
    exact Matrix.posDef_diagonal_iff.mpr fun i ↦ mul_pos hε (hu i)
  rw [add_comm]
  exact hD_pd.add_posSemidef hQ_psd

/-- **General solving algorithm descent step** (`\label{alg-general}`, `sqn.tex` `lines 1260–1263`):
when $B_k \succ 0$, $B_k p_k = -\bar{g}_k$ for $\bar{g}_k = g_k + \bar{\epsilon}$ with
$\|\bar{\epsilon}\| < \mathrm{quasiNewtonNoiseBound}(B_k, \bar{g}_k)$, and the exact line search
$\alpha_k = \mathrm{quadraticExactStep}\ H\ g_k\ p_k$ is computed using the true gradient
$g_k = H x_k + c$, we have $\alpha_k > 0$ and strict decrease $q(x_k + \alpha_k p_k) < q(x_k)$. -/
theorem quadraticObj_add_exactStep_avg_lt {H B_k : Matrix ι ι ℝ}
    {c x_k g_bar ε_bar p_k : EuclideanSpace ℝ ι} (d : ℝ)
    (hH : H.PosDef) (hB : B_k.PosDef)
    (hg_bar : g_bar = quadraticGrad H c x_k + ε_bar)
    (hnoise : ‖ε_bar‖ < quasiNewtonNoiseBound B_k g_bar)
    (hp : B_k.toEuclideanLin p_k = -g_bar) :
    0 < quadraticExactStep H (quadraticGrad H c x_k) p_k ∧
      quadraticObj H c d (x_k + quadraticExactStep H (quadraticGrad H c x_k) p_k • p_k) <
        quadraticObj H c d x_k :=
  ⟨quadraticExactStep_pos_of_isDescentDir hH (isDescentDir_of_noisy_grad hg_bar hB hnoise hp),
    quadraticObj_lt_of_noisy_grad d hH hg_bar hB hnoise hp⟩

end AlgorithmAndTestProblems

/-! ### 5. Concrete `Fin 2` witnesses and erratum counterexample -/

section FinTwoWitnesses

/-- Concrete two-dimensional (`Fin 2`) witness for `(CSA)` with `S = 3`
scenarios on `Fin 3`, risk level `β = 1 / 3` (`⌊3 * (1 / 3)⌋ = 1` outlier allowed), showing
strict empirical chance-constraint satisfaction under `uniformOn Set.univ` and positive-definite
averaged-gradient recovery. -/
theorem exists_finTwo_csa_witness :
    ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (g : ℕ → EuclideanSpace ℝ (Fin 2))
      (g_tilde p_k : Fin 3 → EuclideanSpace ℝ (Fin 2)) (t : ℕ → ℝ) (z : Fin 3 → ℕ),
      V = Matrix.diagonal ![2, 1] ∧
      IsModelCSAFeasible V g g_tilde 1 1 0 (1 / 3) 10 (1 / 4) 0 t p_k z ∧
      IsModelCSFeasible (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)))
        V g g_tilde 1 0 (1 / 3) 0 t p_k ∧
      let g_bar := sampleAvgGrad g_tilde
      let B_bar := V + (0 : ℝ) • outerProd (g_bar - g 0) (g_bar - g 0)
      B_bar.PosDef ∧
      (shiftedRankOneMatrix B_bar (g_bar - g 0) 0
        (lowRankRho B_bar (g_bar - g 0) 0 0)).PosDef := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have hV : V.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let g_tilde : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![2, 0]]
  let p_k : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ lowRankDir (randomShiftedBaseMatrix V (g 0) g_tilde 0 ω) (g_tilde ω - g 0) (g_tilde ω) 0
  let t : ℕ → ℝ := fun _ ↦ 2
  let z : Fin 3 → ℕ := ![0, 0, 1]
  have hB_tilde : ∀ ω : Fin 3, randomShiftedBaseMatrix V (g 0) g_tilde 0 ω = V := fun ω ↦ by
    simp [randomShiftedBaseMatrix_def]
  have hVinv : V⁻¹ = Matrix.diagonal ![(2 : ℝ)⁻¹, 1] := Matrix.inv_eq_left_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two])
  have hu_eq : ∀ ω : Fin 3, g_tilde ω - g 0 = WithLp.toLp 2 ![2, 0] := fun ω ↦ by
    fin_cases ω <;> simp [g_tilde, g]
  have hp_eq : ∀ ω : Fin 3, p_k ω = WithLp.toLp 2 ![-1, 0] := fun ω ↦ by
    dsimp only [p_k]
    rw [hB_tilde ω, lowRankDir_zero]
    have hgω : g_tilde ω = WithLp.toLp 2 ![2, 0] := by fin_cases ω <;> rfl
    rw [hgω]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hVinv, Matrix.mulVec_diagonal]
  have hinner_u : ∀ ω : Fin 3,
      ⟪g_tilde ω - g 0, (randomShiftedBaseMatrix V (g 0) g_tilde 0 ω)⁻¹.toEuclideanLin
        (g_tilde ω - g 0)⟫_ℝ = 2 := fun ω ↦ by
    rw [hB_tilde ω, hu_eq ω, PiLp.inner_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hVinv, Matrix.mulVec_diagonal,
      Fin.sum_univ_two]
  have hinner_up : ∀ ω : Fin 3, ⟪g_tilde ω - g 0, p_k ω⟫_ℝ = -2 := fun ω ↦ by
    rw [hu_eq ω, hp_eq ω, PiLp.inner_apply]; simp [Fin.sum_univ_two]
  have hCSA : IsModelCSAFeasible V g g_tilde 1 1 0 (1 / 3) 10 (1 / 4) 0 t p_k z := by
    refine ⟨fun ω ↦ ?_, ?_, fun ω ↦ by fin_cases ω <;> simp [z]⟩
    · refine ⟨fun i hi ↦ by simp at hi, fun _ ↦ ?_, rfl, ?_⟩
      · rw [hinner_up ω]
        fin_cases ω <;> simp [t, z]
        norm_num
      · rw [hinner_u ω]
        fin_cases ω <;> simp [z] <;> norm_num
    · have hcard : (Fintype.card (Fin 3) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
      rw [hcard, Nat.floor_one, Fin.sum_univ_three]
      simp [z]
  have hCS := isModelCSFeasible_uniformOn_of_isModelCSAFeasible (le_refl 1) (by norm_num)
    (by norm_num) hCSA
  refine ⟨V, g, g_tilde, p_k, t, z, rfl, hCSA, hCS, ?_, ?_⟩
  · simpa using hV
  · simpa using hV

/-- Erratum counterexample for `\label{eqn-rhocsa}` (`(4.8)`, `sqn.tex` line 1180): in `ℝ²`
(`Fin 2`), with `V = diag(2, 1)`, `ρ_hat = 1`, `g_prev = 0`, `g_bar = ![2, 0]`, and `γ = 0`,
`B_bar = diag(6, 1)` is positive definite and `lowRankDir B_bar u g_bar 0 = -B_bar⁻¹ g_bar =
![-1/3, 0]`. Setting `ρ_k = lowRankRho B_bar u 1 0 = 1` recovers `B_k = B_bar` and
`B_k p_k = -g_bar`, whereas the unshifted formula `γ / (1 + γ ⟪u, B_bar⁻¹ u⟫) = 0` gives
`B_wrong = diag(2, 1)` with `B_wrong p_k = ![-2/3, 0] ≠ -g_bar`. -/
theorem exists_finTwo_csa_rho_mismatch_witness :
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let g_prev : EuclideanSpace ℝ (Fin 2) := 0
    let g_bar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let u := g_bar - g_prev
    let B_bar := V + (1 : ℝ) • outerProd u u
    let p_k := lowRankDir B_bar u g_bar 0
    let ρ_unshifted : ℝ := (0 : ℝ) / (1 + (0 : ℝ) * ⟪u, B_bar⁻¹.toEuclideanLin u⟫_ℝ)
    (shiftedRankOneMatrix B_bar u 1 (lowRankRho B_bar u 1 0)).toEuclideanLin p_k = -g_bar ∧
      (shiftedRankOneMatrix B_bar u 1 ρ_unshifted).toEuclideanLin p_k ≠ -g_bar := by
  intro V g_prev g_bar u B_bar p_k ρ_unshifted
  have hB_bar_eq : B_bar = Matrix.diagonal ![6, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B_bar, V, u, g_bar, g_prev]
    norm_num
  have hB_bar_inv : B_bar⁻¹ = Matrix.diagonal ![(6 : ℝ)⁻¹, 1] := by
    rw [hB_bar_eq]
    exact Matrix.inv_eq_left_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hp_eq : p_k = WithLp.toLp 2 ![-(1 / 3 : ℝ), 0] := by
    dsimp only [p_k]
    rw [lowRankDir_zero]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [g_bar, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hB_bar_inv,
        Matrix.mulVec_diagonal]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [lowRankRho_zero, shiftedRankOneMatrix_self, hp_eq]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [g_bar, hB_bar_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal]
    norm_num
  · intro hbad
    have h0 := congr_fun (congr_arg WithLp.ofLp hbad) 0
    have hρ0 : ρ_unshifted = 0 := by simp [ρ_unshifted]
    rw [hρ0, hp_eq] at h0
    simp [shiftedRankOneMatrix_def, hB_bar_eq, u, g_bar, g_prev, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0

end FinTwoWitnesses

end Papers.arxiv_2109_00072

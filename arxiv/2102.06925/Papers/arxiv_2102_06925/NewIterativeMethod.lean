module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yogita Mahatekar, Pallavi S. Scindia, "A New family of methods for solving delay differential
equations", arXiv:2102.06925 (2021-02-13), https://arxiv.org/abs/2102.06925. Original paper
copyright (c) 2021 Yogita Mahatekar, Pallavi S. Scindia, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.FixedPoint.DaftardarJafari
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

/-!
# New Iterative Method and Theta-Method Family for Delay Differential Equations

Uniform-grid delay history approximation, the Daftardar-Gejji–Jafari New Iterative Method (NIM)
for operator equations $u = f_0 + L(u) + N(u)$ with Banach-space contraction convergence (recalled
from `DaftardarJafari`), the implicit $\theta$-method for delay differential equations, the
explicit three-term NIM $\theta$-method family (including $\theta \in \{1, 1/2, 0, 3/4\}$ and
delay-independent ODE reduction), its three-stage Butcher tableau representation and
node-consistency characterization, and coordinatewise stage and step formulas for
finite-dimensional systems of delay differential equations.

## Main declarations

- `Papers.arxiv_2102_06925.gridTime`, `Papers.arxiv_2102_06925.delayApprox`,
  `Papers.arxiv_2102_06925.delayApprox_time_mem_Icc_of_lt`: uniform temporal grid nodes
  $t_n = n h$ and retarded history/grid lookup $\nu_n$ on $[-\tau, 0]$ ($\tau = m h$).
- `Papers.arxiv_2102_06925.nimTerm`, `Papers.arxiv_2102_06925.nimPartialSum`,
  `Papers.arxiv_2102_06925.nimNonlinearTerm`,
  `Papers.arxiv_2102_06925.nimPartialSum_succ_succ`,
  `Papers.arxiv_2102_06925.nimPartialSum_three_of_zero`,
  `Papers.arxiv_2102_06925.existsUnique_nim_fixedPoint`,
  `Papers.arxiv_2102_06925.nim_contraction_convergence`: Daftardar-Gejji–Jafari NIM series
  terms, telescoping partial-sum recurrence, and Banach-space series convergence with a priori
  error bounds.
- `Papers.arxiv_2102_06925.IsImplicitThetaStep`,
  `Papers.arxiv_2102_06925.existsUnique_isImplicitThetaStep`,
  `Papers.arxiv_2102_06925.isImplicitThetaStep_one_iff`,
  `Papers.arxiv_2102_06925.isImplicitThetaStep_zero_iff`,
  `Papers.arxiv_2102_06925.isImplicitThetaStep_half_iff`: implicit $\theta$-method step
  relation, Banach contraction solvability when $|h \theta| L_1 < 1$, and specializations to
  implicit Euler, explicit Euler, and the implicit trapezoidal rule.
- `Papers.arxiv_2102_06925.delayThetaK1`, `Papers.arxiv_2102_06925.delayThetaK2`,
  `Papers.arxiv_2102_06925.delayThetaK3`, `Papers.arxiv_2102_06925.delayThetaStep`,
  `Papers.arxiv_2102_06925.delayThetaStep_eq_expanded`,
  `Papers.arxiv_2102_06925.delayThetaStep_eq_nimPartialSum_three`,
  `Papers.arxiv_2102_06925.delayThetaSeq`,
  `Papers.arxiv_2102_06925.delayThetaStep_one`,
  `Papers.arxiv_2102_06925.delayThetaStep_half`,
  `Papers.arxiv_2102_06925.delayThetaStep_zero`,
  `Papers.arxiv_2102_06925.delayThetaStep_three_quarters`,
  `Papers.arxiv_2102_06925.delayThetaStep_of_delay_indep`,
  `Papers.arxiv_2102_06925.delayThetaSeq_of_delay_indep`: three-stage NIM $\theta$-method
  stages, step map, full trajectory sequence, special cases, and delay-free ODE reduction.
- `Papers.arxiv_2102_06925.nimThetaTableau`,
  `Papers.arxiv_2102_06925.nimThetaTableau_isExplicit`,
  `Papers.arxiv_2102_06925.nimThetaTableau_isOrderOne`,
  `Papers.arxiv_2102_06925.nimThetaTableau_isOrderTwo_iff`,
  `Papers.arxiv_2102_06925.nimThetaTableau_isNodeConsistent_iff`,
  `Papers.arxiv_2102_06925.nimThetaTableau_explicitStepNonauto_eq`: three-stage Butcher
  tableau of the NIM $\theta$-family, order conditions, non-Runge–Kutta node-inconsistency for
  $\theta \neq 0$, and equivalence with `ButcherTableau.explicitStepNonauto` for ODEs.
- `Papers.arxiv_2102_06925.delayApprox_pi`, `Papers.arxiv_2102_06925.delayThetaK1_pi`,
  `Papers.arxiv_2102_06925.delayThetaK2_pi`, `Papers.arxiv_2102_06925.delayThetaK3_pi`,
  `Papers.arxiv_2102_06925.delayThetaStep_pi`: coordinatewise formulas for $d$-component
  systems on `Fin d → ℝ`.

## Source correspondence

- `p5familyddewithjpg.tex` (`arXiv:2102.06925v1`):
  - `` (§2.2, lines 53–62): `Papers.arxiv_2102_06925.gridTime`,
    `Papers.arxiv_2102_06925.gridTime_sub_delay`, `Papers.arxiv_2102_06925.delayApprox`,
    `Papers.arxiv_2102_06925.delayApprox_of_ge`,
    `Papers.arxiv_2102_06925.delayApprox_of_lt`,
    `Papers.arxiv_2102_06925.delayApprox_time_mem_Icc_of_lt`.
  - ``, `` (§2.3, lines 64–81): `Papers.arxiv_2102_06925.nimTerm`,
    `Papers.arxiv_2102_06925.nimNonlinearTerm`, `Papers.arxiv_2102_06925.nimPartialSum`,
    `Papers.arxiv_2102_06925.nimPartialSum_one`,
    `Papers.arxiv_2102_06925.nimPartialSum_two`,
    `Papers.arxiv_2102_06925.nimPartialSum_succ_succ`,
    `Papers.arxiv_2102_06925.nimPartialSum_three_of_zero`,
    `Papers.arxiv_2102_06925.existsUnique_nim_fixedPoint`,
    `Papers.arxiv_2102_06925.nim_contraction_convergence`.
  - ``, ``, `` (§3, lines 82–95):
    `Papers.arxiv_2102_06925.IsImplicitThetaStep`,
    `Papers.arxiv_2102_06925.isImplicitThetaStep_one_iff`,
    `Papers.arxiv_2102_06925.isImplicitThetaStep_zero_iff`,
    `Papers.arxiv_2102_06925.isImplicitThetaStep_half_iff`,
    `Papers.arxiv_2102_06925.existsUnique_isImplicitThetaStep`.
  - ``, ``, ``, ``, ``,
    `` (§3.1, lines 96–188): `Papers.arxiv_2102_06925.delayThetaK1`,
    `Papers.arxiv_2102_06925.delayThetaK2`, `Papers.arxiv_2102_06925.delayThetaK3`,
    `Papers.arxiv_2102_06925.delayThetaStep`,
    `Papers.arxiv_2102_06925.delayThetaStep_eq_expanded`,
    `Papers.arxiv_2102_06925.delayThetaStep_eq_nimPartialSum_three`,
    `Papers.arxiv_2102_06925.delayThetaSeq`,
    `Papers.arxiv_2102_06925.delayThetaStep_one`,
    `Papers.arxiv_2102_06925.delayThetaStep_half`,
    `Papers.arxiv_2102_06925.delayThetaStep_zero`,
    `Papers.arxiv_2102_06925.delayThetaStep_three_quarters`,
    `Papers.arxiv_2102_06925.delayThetaStep_of_delay_indep`,
    `Papers.arxiv_2102_06925.delayThetaSeq_of_delay_indep`.
  - `` (§3.2, lines 189–216): `Papers.arxiv_2102_06925.nimThetaTableau`,
    `Papers.arxiv_2102_06925.nimThetaTableau_isExplicit`,
    `Papers.arxiv_2102_06925.nimThetaTableau_isOrderOne`,
    `Papers.arxiv_2102_06925.nimThetaTableau_isOrderTwo_iff`,
    `Papers.arxiv_2102_06925.nimThetaTableau_isNodeConsistent_iff`,
    `Papers.arxiv_2102_06925.nimThetaTableau_explicitStepNonauto_eq`.
  - ``, `` (§3.3, lines 217–229):
    `Papers.arxiv_2102_06925.delayApprox_pi`, `Papers.arxiv_2102_06925.delayThetaK1_pi`,
    `Papers.arxiv_2102_06925.delayThetaK2_pi`, `Papers.arxiv_2102_06925.delayThetaK3_pi`,
    `Papers.arxiv_2102_06925.delayThetaStep_pi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_06925

open PaperLib
open scoped Topology

/-! ### Uniform Temporal Grid and Delay Term Approximation -/

section GridAndDelay

/-- Uniform temporal grid node $t_n = n h$ at step size $h \in \mathbb{R}$ and index $n \in
\mathbb{N}$. -/
def gridTime (h : ℝ) (n : ℕ) : ℝ := (n : ℝ) * h

/-- Definitional unfolding of `gridTime`. -/
lemma gridTime_def (h : ℝ) (n : ℕ) : gridTime h n = (n : ℝ) * h := by rfl

/-- At grid index `0`, `gridTime h 0 = 0`. -/
@[simp, grind =] lemma gridTime_zero (h : ℝ) : gridTime h 0 = 0 := by
  simp [gridTime]

/-- Advancing one grid index increments `gridTime` by `h`. -/
@[simp, grind =] theorem gridTime_succ (h : ℝ) (n : ℕ) :
    gridTime h (n + 1) = gridTime h n + h := by
  simp [gridTime, add_mul]

/-- When `m ≤ n`, shifting `gridTime h n` back by delay `m * h` yields `gridTime h (n - m)`. -/
theorem gridTime_sub_delay (h : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    gridTime h n - (m : ℝ) * h = gridTime h (n - m) := by
  simp [gridTime, Nat.cast_sub hmn, sub_mul]

/-- Discrete delay approximation $\nu_n$ at uniform grid delay $\tau = m h$: returns the computed
state `y (n - m)` when `m ≤ n`, and evaluates the history function `φ` at `n * h - m * h` when
`n < m`. -/
def delayApprox {E : Type*} (φ : ℝ → E) (h : ℝ) (m : ℕ) (y : ℕ → E) (n : ℕ) : E :=
  if m ≤ n then y (n - m) else φ ((n : ℝ) * h - (m : ℝ) * h)

/-- Definitional unfolding of `delayApprox`. -/
lemma delayApprox_def {E : Type*} (φ : ℝ → E) (h : ℝ) (m : ℕ) (y : ℕ → E) (n : ℕ) :
    delayApprox φ h m y n =
      if m ≤ n then y (n - m) else φ ((n : ℝ) * h - (m : ℝ) * h) := by
  rfl

/-- For `m ≤ n`, `delayApprox φ h m y n` selects the earlier grid value `y (n - m)`. -/
@[simp, grind =] theorem delayApprox_of_ge {E : Type*} (φ : ℝ → E) (h : ℝ) {m n : ℕ} (y : ℕ → E)
    (hmn : m ≤ n) : delayApprox φ h m y n = y (n - m) :=
  ite_eq_left hmn

/-- For `n < m`, `delayApprox φ h m y n` evaluates the history function `φ` at
`n * h - m * h`. -/
@[simp, grind =] theorem delayApprox_of_lt {E : Type*} (φ : ℝ → E) (h : ℝ) {m n : ℕ} (y : ℕ → E)
    (hnm : n < m) : delayApprox φ h m y n = φ ((n : ℝ) * h - (m : ℝ) * h) :=
  ite_eq_right (not_le.mpr hnm)

/-- When `0 ≤ h` and `n < m`, the retarded time `(n : ℝ) * h - (m : ℝ) * h` lies in the initial
history interval `[-(m : ℝ) * h, 0]`. -/
theorem delayApprox_time_mem_Icc_of_lt {h : ℝ} {m n : ℕ} (hh : 0 ≤ h) (hnm : n < m) :
    (n : ℝ) * h - (m : ℝ) * h ∈ Set.Icc (-(m : ℝ) * h) 0 := by
  refine ⟨?_, ?_⟩
  · linarith [mul_nonneg (Nat.cast_nonneg n) hh]
  · have hle : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm.le
    linarith [mul_le_mul_of_nonneg_right hle hh]

end GridAndDelay

/-! ### Daftardar-Gejji–Jafari New Iterative Method (NIM) -/

section NIMAlgebraic

variable {E : Type*} [AddCommGroup E]

/-- The `n`-th series term $u_n$ of the New Iterative Method for $u = f_0 + L(u) + N(u)$,
recalled from `DaftardarJafari.djmTerm`. -/
abbrev nimTerm (f₀ : E) (L N : E → E) : ℕ → E :=
  DaftardarJafari.djmTerm f₀ L N

/-- Decomposed nonlinear increment $G_i$ of the New Iterative Method: $G_0 = N(f_0)$ and
$G_{i+1} = N\bigl(\sum_{j=0}^{i+1} u_j\bigr) - N\bigl(\sum_{j=0}^i u_j\bigr)$, recalled from
`DaftardarJafari.djmNonlinTerm`. -/
abbrev nimNonlinearTerm (f₀ : E) (L N : E → E) : ℕ → E :=
  DaftardarJafari.djmNonlinTerm f₀ L N

/-- The `k`-term NIM partial sum $\sum_{i=0}^{k-1} u_i$ for $u = f_0 + L(u) + N(u)$, recalled from
`DaftardarJafari.djmPartialSum`. -/
abbrev nimPartialSum (f₀ : E) (L N : E → E) : ℕ → E :=
  DaftardarJafari.djmPartialSum f₀ L N

/-- Definitional unfolding of `nimPartialSum`. -/
lemma nimPartialSum_def (f₀ : E) (L N : E → E) (k : ℕ) :
    nimPartialSum f₀ L N k = ∑ i ∈ Finset.range k, nimTerm f₀ L N i :=
  DaftardarJafari.djmPartialSum_def f₀ L N k

/-- The `0`-term NIM partial sum vanishes. -/
lemma nimPartialSum_zero (f₀ : E) (L N : E → E) :
    nimPartialSum f₀ L N 0 = 0 :=
  DaftardarJafari.djmPartialSum_zero f₀ L N

/-- Adding one NIM term advances `nimPartialSum` from `k` to `k + 1`. -/
theorem nimPartialSum_succ (f₀ : E) (L N : E → E) (k : ℕ) :
    nimPartialSum f₀ L N (k + 1) = nimPartialSum f₀ L N k + nimTerm f₀ L N k :=
  DaftardarJafari.djmPartialSum_succ f₀ L N k

/-- Initial NIM nonlinear term $G_0 = N(f_0)$. -/
lemma nimNonlinearTerm_zero (f₀ : E) (L N : E → E) :
    nimNonlinearTerm f₀ L N 0 = N f₀ :=
  DaftardarJafari.djmNonlinTerm_zero f₀ L N

/-- Higher NIM nonlinear term $G_{i+1} = N(S_{i+2}) - N(S_{i+1})$. -/
lemma nimNonlinearTerm_succ (f₀ : E) (L N : E → E) (i : ℕ) :
    nimNonlinearTerm f₀ L N (i + 1) =
      N (nimPartialSum f₀ L N (i + 2)) - N (nimPartialSum f₀ L N (i + 1)) :=
  DaftardarJafari.djmNonlinTerm_succ_eq_sub_djmPartialSum f₀ L N i

/-- Initial NIM series term $u_0 = f_0$. -/
lemma nimTerm_zero (f₀ : E) (L N : E → E) :
    nimTerm f₀ L N 0 = f₀ :=
  DaftardarJafari.djmTerm_zero f₀ L N

/-- Recursive NIM series term identity $u_{n+1} = L(u_n) + G_n$. -/
theorem nimTerm_succ (f₀ : E) (L N : E → E) (n : ℕ) :
    nimTerm f₀ L N (n + 1) = L (nimTerm f₀ L N n) + nimNonlinearTerm f₀ L N n :=
  DaftardarJafari.djmTerm_succ f₀ L N n

/-- One-term NIM partial sum $S_1 = u_0 = f_0$. -/
theorem nimPartialSum_one (f₀ : E) (L N : E → E) :
    nimPartialSum f₀ L N 1 = f₀ :=
  DaftardarJafari.djmPartialSum_one f₀ L N

/-- Two-term NIM partial sum $S_2 = u_0 + u_1 = f_0 + L(f_0) + N(f_0)$. -/
@[grind =] theorem nimPartialSum_two (f₀ : E) (L N : E → E) :
    nimPartialSum f₀ L N 2 = f₀ + L f₀ + N f₀ := by
  rw [nimPartialSum_succ, nimPartialSum_one, nimTerm_succ, nimTerm_zero, nimNonlinearTerm_zero,
    add_assoc]

/-- Telescoping fixed-point iteration identity for NIM partial sums under an additive operator `L`:
$S_{k+2} = f_0 + L(S_{k+1}) + N(S_{k+1})$ for every $k \in \mathbb{N}$. -/
theorem nimPartialSum_succ_succ (f₀ : E) {L : E → E} (hL : ∀ x y : E, L (x + y) = L x + L y)
    (N : E → E) (k : ℕ) :
    nimPartialSum f₀ L N (k + 2) =
      f₀ + L (nimPartialSum f₀ L N (k + 1)) + N (nimPartialSum f₀ L N (k + 1)) :=
  DaftardarJafari.djmPartialSum_add_two hL k

/-- Three-term NIM partial sum when $L = 0$: $S_3 = f_0 + N(f_0 + N(f_0))$. -/
@[grind =] theorem nimPartialSum_three_of_zero (f₀ : E) (N : E → E) :
    nimPartialSum f₀ 0 N 3 = f₀ + N (f₀ + N f₀) := by
  have hzero : ∀ x y : E, (0 : E → E) (x + y) = (0 : E → E) x + (0 : E → E) y :=
    fun _ _ ↦ (add_zero 0).symm
  rw [nimPartialSum_succ_succ f₀ hzero N 1, nimPartialSum_two]
  simp

end NIMAlgebraic

section NIMContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma lipschitzWith_nimMap (f₀ : E) (L : E →ₗ[ℝ] E) (N : E → E) {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hL : ∀ u : E, ‖L u‖ ≤ q₁ * ‖u‖)
    (hN : ∀ u v : E, ‖N u - N v‖ ≤ q₂ * ‖u - v‖) :
    LipschitzWith ⟨q₁ + q₂, add_nonneg hq₁ hq₂⟩ (fun u : E ↦ f₀ + L u + N u) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  change dist (f₀ + L u + N u) (f₀ + L v + N v) ≤ (q₁ + q₂) * dist u v
  rw [dist_eq_norm, dist_eq_norm]
  have hsplit : (f₀ + L u + N u) - (f₀ + L v + N v) = L (u - v) + (N u - N v) := by
    rw [L.map_sub]; abel
  calc
    ‖(f₀ + L u + N u) - (f₀ + L v + N v)‖
        = ‖L (u - v) + (N u - N v)‖ := congrArg norm hsplit
    _ ≤ ‖L (u - v)‖ + ‖N u - N v‖ := norm_add_le _ _
    _ ≤ q₁ * ‖u - v‖ + q₂ * ‖u - v‖ := add_le_add (hL (u - v)) (hN u v)
    _ = (q₁ + q₂) * ‖u - v‖ := by ring

private lemma contractingWith_nimMap (f₀ : E) (L : E →ₗ[ℝ] E) (N : E → E) {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ < 1)
    (hL : ∀ u : E, ‖L u‖ ≤ q₁ * ‖u‖) (hN : ∀ u v : E, ‖N u - N v‖ ≤ q₂ * ‖u - v‖) :
    ContractingWith ⟨q₁ + q₂, add_nonneg hq₁ hq₂⟩ (fun u : E ↦ f₀ + L u + N u) :=
  ⟨by exact_mod_cast hq, lipschitzWith_nimMap f₀ L N hq₁ hq₂ hL hN⟩

/-- Geometric decay bound `‖u_{k+1}‖ ≤ (q₁ + q₂)^k * ‖u_1‖` on NIM series terms when `L` is
`q₁`-bounded and `N` is `q₂`-Lipschitz. -/
theorem norm_nimTerm_succ_le (f₀ : E) (L : E →ₗ[ℝ] E) (N : E → E) {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hL : ∀ u : E, ‖L u‖ ≤ q₁ * ‖u‖)
    (hN : ∀ u v : E, ‖N u - N v‖ ≤ q₂ * ‖u - v‖) (k : ℕ) :
    ‖nimTerm f₀ L N (k + 1)‖ ≤ (q₁ + q₂) ^ k * ‖nimTerm f₀ L N 1‖ := by
  have hLip := lipschitzWith_nimMap f₀ L N hq₁ hq₂ hL hN
  have hdist : dist f₀ (f₀ + L f₀ + N f₀) = ‖nimTerm f₀ L N 1‖ := by
    rw [dist_comm, dist_eq_norm, add_assoc, add_sub_cancel_left, nimTerm_succ, nimTerm_zero,
      nimNonlinearTerm_zero]
  calc
    ‖nimTerm f₀ L N (k + 1)‖
        = ‖nimPartialSum f₀ L N (k + 2) - nimPartialSum f₀ L N (k + 1)‖ := by
          rw [DaftardarJafari.djmPartialSum_sub_djmPartialSum]
    _ = dist ((fun u ↦ f₀ + L u + N u)^[k] f₀) ((fun u ↦ f₀ + L u + N u)^[k + 1] f₀) := by
          rw [← DaftardarJafari.djmPartialSum_succ_eq_iterate L.map_add k,
            ← DaftardarJafari.djmPartialSum_succ_eq_iterate L.map_add (k + 1),
            dist_comm, dist_eq_norm]
    _ ≤ dist f₀ (f₀ + L f₀ + N f₀) * (q₁ + q₂) ^ k :=
          hLip.dist_iterate_succ_le_geometric f₀ k
    _ = (q₁ + q₂) ^ k * ‖nimTerm f₀ L N 1‖ := by
          rw [hdist, mul_comm]

/-- Unique solvability (`∃!`) of the operator equation $u = f_0 + L(u) + N(u)$ on a Banach space
`E` when `‖L u‖ ≤ q₁ * ‖u‖`, `‖N u - N v‖ ≤ q₂ * ‖u - v‖`, `0 ≤ q₁`, `0 ≤ q₂`, and
`q₁ + q₂ < 1`. -/
theorem existsUnique_nim_fixedPoint [CompleteSpace E] (f₀ : E) (L : E →ₗ[ℝ] E) (N : E → E)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ < 1)
    (hL : ∀ u : E, ‖L u‖ ≤ q₁ * ‖u‖) (hN : ∀ u v : E, ‖N u - N v‖ ≤ q₂ * ‖u - v‖) :
    ∃! u : E, u = f₀ + L u + N u :=
  DaftardarJafari.existsUnique_fixedPoint_of_contractingWith
    (contractingWith_nimMap f₀ L N hq₁ hq₂ hq hL hN)

/-- Contraction convergence of the New Iterative Method on a Banach space `E`: under
`‖L u‖ ≤ q₁ * ‖u‖`, `‖N u - N v‖ ≤ q₂ * ‖u - v‖`, `0 ≤ q₁`, `0 ≤ q₂`, and `q₁ + q₂ < 1`, there
exists a unique fixed point `u` of `u = f₀ + L u + N u`, the NIM series `nimTerm f₀ L N` sums
unconditionally to `u`, and the `(k + 1)`-term partial sum satisfies the a priori error bound
`‖nimPartialSum f₀ L N (k + 1) - u‖ ≤ (q₁ + q₂)^k / (1 - (q₁ + q₂)) * ‖nimTerm f₀ L N 1‖`. -/
theorem nim_contraction_convergence [CompleteSpace E] (f₀ : E) (L : E →ₗ[ℝ] E) (N : E → E)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ < 1)
    (hL : ∀ u : E, ‖L u‖ ≤ q₁ * ‖u‖) (hN : ∀ u v : E, ‖N u - N v‖ ≤ q₂ * ‖u - v‖) :
    ∃ u : E, u = f₀ + L u + N u ∧ (∀ v : E, v = f₀ + L v + N v → v = u) ∧
      HasSum (nimTerm f₀ L N) u ∧
      ∀ k : ℕ, ‖nimPartialSum f₀ L N (k + 1) - u‖ ≤
        (q₁ + q₂) ^ k / (1 - (q₁ + q₂)) * ‖nimTerm f₀ L N 1‖ := by
  rcases DaftardarJafari.existsUnique_hasSum_djmTerm_of_contractingWith L.map_add
      (contractingWith_nimMap f₀ L N hq₁ hq₂ hq hL hN) with
    ⟨u, hu, huniq, -, hsum, -, herr⟩
  refine ⟨u, hu, huniq, hsum, fun k ↦ ?_⟩
  rw [nimTerm_succ, nimTerm_zero, nimNonlinearTerm_zero]
  exact herr k

end NIMContraction

/-! ### Implicit $\theta$-Method and Three-Term NIM $\theta$-Method Family -/

section ImplicitThetaAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Implicit $\theta$-method step relation
$y_1 = y_0 + h \bigl((1 - \theta) f(t_0, y_0, u_0) + \theta f(t_1, y_1, u_1)\bigr)$
for a delay differential equation right-hand side `f : ℝ → E → E → E`. -/
def IsImplicitThetaStep (f : ℝ → E → E → E) (h θ t₀ t₁ : ℝ) (y₀ u₀ u₁ y₁ : E) : Prop :=
  y₁ = y₀ + h • ((1 - θ) • f t₀ y₀ u₀ + θ • f t₁ y₁ u₁)

/-- Definitional unfolding of `IsImplicitThetaStep`. -/
lemma isImplicitThetaStep_def (f : ℝ → E → E → E) (h θ t₀ t₁ : ℝ) (y₀ u₀ u₁ y₁ : E) :
    IsImplicitThetaStep f h θ t₀ t₁ y₀ u₀ u₁ y₁ =
      (y₁ = y₀ + h • ((1 - θ) • f t₀ y₀ u₀ + θ • f t₁ y₁ u₁)) := by
  rfl

/-- Characterization of `IsImplicitThetaStep` by the implicit $\theta$-quadrature equation. -/
@[simp, grind =] lemma isImplicitThetaStep_iff {f : ℝ → E → E → E} {h θ t₀ t₁ : ℝ}
    {y₀ u₀ u₁ y₁ : E} :
    IsImplicitThetaStep f h θ t₀ t₁ y₀ u₀ u₁ y₁ ↔
      y₁ = y₀ + h • ((1 - θ) • f t₀ y₀ u₀ + θ • f t₁ y₁ u₁) := Iff.rfl

/-- At `θ = 1`, `IsImplicitThetaStep` reduces to the implicit Euler step equation
`y₁ = y₀ + h • f t₁ y₁ u₁`. -/
theorem isImplicitThetaStep_one_iff {f : ℝ → E → E → E} {h t₀ t₁ : ℝ} {y₀ u₀ u₁ y₁ : E} :
    IsImplicitThetaStep f h 1 t₀ t₁ y₀ u₀ u₁ y₁ ↔ y₁ = y₀ + h • f t₁ y₁ u₁ := by
  simp

/-- At `θ = 0`, `IsImplicitThetaStep` reduces to the explicit Euler step equation
`y₁ = y₀ + h • f t₀ y₀ u₀`. -/
theorem isImplicitThetaStep_zero_iff {f : ℝ → E → E → E} {h t₀ t₁ : ℝ} {y₀ u₀ u₁ y₁ : E} :
    IsImplicitThetaStep f h 0 t₀ t₁ y₀ u₀ u₁ y₁ ↔ y₁ = y₀ + h • f t₀ y₀ u₀ := by
  simp

/-- At `θ = 1 / 2`, `IsImplicitThetaStep` reduces to the implicit trapezoidal rule
`y₁ = y₀ + (h / 2) • (f t₀ y₀ u₀ + f t₁ y₁ u₁)`. -/
theorem isImplicitThetaStep_half_iff {f : ℝ → E → E → E} {h t₀ t₁ : ℝ} {y₀ u₀ u₁ y₁ : E} :
    IsImplicitThetaStep f h (1 / 2) t₀ t₁ y₀ u₀ u₁ y₁ ↔
      y₁ = y₀ + (h / 2) • (f t₀ y₀ u₀ + f t₁ y₁ u₁) := by
  rw [isImplicitThetaStep_iff]
  have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hmul : h * (1 / 2 : ℝ) = h / 2 := by ring
  rw [h12, ← smul_add, smul_smul, hmul]

end ImplicitThetaAlgebraic

section ImplicitThetaContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Banach contraction existence and uniqueness (`∃!`) for the implicit $\theta$-method step on a
complete normed space when `f t₁ · u₁` is `L₁`-Lipschitz and `|h * θ| * L₁ < 1`. -/
theorem existsUnique_isImplicitThetaStep [CompleteSpace E] {f : ℝ → E → E → E}
    {h θ t₀ t₁ L₁ : ℝ} {y₀ u₀ u₁ : E}
    (hf : ∀ x₁ x₂ : E, ‖f t₁ x₁ u₁ - f t₁ x₂ u₁‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hcontr : |h * θ| * L₁ < 1) :
    ∃! y₁ : E, IsImplicitThetaStep f h θ t₀ t₁ y₀ u₀ u₁ y₁ := by
  let q : ℝ := max (|h * θ| * L₁) 0
  let G : E → E := fun y₁ ↦ y₀ + h • ((1 - θ) • f t₀ y₀ u₀ + θ • f t₁ y₁ u₁)
  have hq0 : 0 ≤ q := le_max_right _ _
  have hq1 : q < 1 := max_lt hcontr zero_lt_one
  have hc : ContractingWith ⟨q, hq0⟩ G := by
    refine ⟨by exact_mod_cast hq1, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
    change dist (G x₁) (G x₂) ≤ q * dist x₁ x₂
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : G x₁ - G x₂ = (h * θ) • (f t₁ x₁ u₁ - f t₁ x₂ u₁) := by
      dsimp only [G]
      simp only [smul_add, smul_smul]
      rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← smul_sub]
    calc
      ‖G x₁ - G x₂‖ = |h * θ| * ‖f t₁ x₁ u₁ - f t₁ x₂ u₁‖ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs]
      _ ≤ |h * θ| * (L₁ * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left (hf x₁ x₂) (abs_nonneg _)
      _ = (|h * θ| * L₁) * ‖x₁ - x₂‖ := by ring
      _ ≤ q * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  refine ⟨hc.fixedPoint G, hc.fixedPoint_isFixedPt.symm, fun y₁ hy₁ ↦ ?_⟩
  exact hc.fixedPoint_unique hy₁.symm

end ImplicitThetaContraction

section DelayThetaMethod

variable {E : Type*}

/-- First stage $k_1 = f(t_0, y_0, u_0)$ of the NIM $\theta$-method family. -/
def delayThetaK1 (f : ℝ → E → E → E) (t₀ : ℝ) (y₀ u₀ : E) : E :=
  f t₀ y₀ u₀

/-- Definitional unfolding of `delayThetaK1`. -/
lemma delayThetaK1_def (f : ℝ → E → E → E) (t₀ : ℝ) (y₀ u₀ : E) :
    delayThetaK1 f t₀ y₀ u₀ = f t₀ y₀ u₀ := by rfl

variable [AddCommGroup E] [Module ℝ E]

/-- Second stage $k_2 = f(t_1, y_0 + h(1 - \theta) k_1, u_1)$ of the NIM $\theta$-method
family. -/
def delayThetaK2 (f : ℝ → E → E → E) (h θ t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) : E :=
  f t₁ (y₀ + (h * (1 - θ)) • delayThetaK1 f t₀ y₀ u₀) u₁

/-- Definitional unfolding of `delayThetaK2`. -/
lemma delayThetaK2_def (f : ℝ → E → E → E) (h θ t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaK2 f h θ t₀ t₁ y₀ u₀ u₁ =
      f t₁ (y₀ + (h * (1 - θ)) • delayThetaK1 f t₀ y₀ u₀) u₁ := by rfl

/-- Third stage $k_3 = f(t_1, y_0 + h(1 - \theta) k_1 + h \theta k_2, u_1)$ of the NIM
$\theta$-method family. -/
def delayThetaK3 (f : ℝ → E → E → E) (h θ t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) : E :=
  f t₁ (y₀ + (h * (1 - θ)) • delayThetaK1 f t₀ y₀ u₀ +
    (h * θ) • delayThetaK2 f h θ t₀ t₁ y₀ u₀ u₁) u₁

/-- Definitional unfolding of `delayThetaK3`. -/
lemma delayThetaK3_def (f : ℝ → E → E → E) (h θ t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaK3 f h θ t₀ t₁ y₀ u₀ u₁ =
      f t₁ (y₀ + (h * (1 - θ)) • delayThetaK1 f t₀ y₀ u₀ +
        (h * θ) • delayThetaK2 f h θ t₀ t₁ y₀ u₀ u₁) u₁ := by rfl

/-- One-step update $y_1 = y_0 + h(1 - \theta) k_1 + h \theta k_3$ of the NIM $\theta$-method
family for delay differential equations. -/
def delayThetaStep (f : ℝ → E → E → E) (h θ t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) : E :=
  y₀ + (h * (1 - θ)) • delayThetaK1 f t₀ y₀ u₀ +
    (h * θ) • delayThetaK3 f h θ t₀ t₁ y₀ u₀ u₁

/-- Definitional unfolding of `delayThetaStep`. -/
lemma delayThetaStep_def (f : ℝ → E → E → E) (h θ t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaStep f h θ t₀ t₁ y₀ u₀ u₁ =
      y₀ + (h * (1 - θ)) • delayThetaK1 f t₀ y₀ u₀ +
        (h * θ) • delayThetaK3 f h θ t₀ t₁ y₀ u₀ u₁ := by rfl

/-- At zero step size `h = 0`, `delayThetaStep` leaves `y₀` unchanged. -/
@[simp, grind =] lemma delayThetaStep_zero_step (f : ℝ → E → E → E) (θ t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaStep f 0 θ t₀ t₁ y₀ u₀ u₁ = y₀ := by
  simp [delayThetaStep]

/-- Single-expression expanded form of `delayThetaStep` obtained before introducing the auxiliary
stages $k_1, k_2, k_3$. -/
theorem delayThetaStep_eq_expanded (f : ℝ → E → E → E) (h θ t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaStep f h θ t₀ t₁ y₀ u₀ u₁ =
      y₀ + (h * (1 - θ)) • f t₀ y₀ u₀ +
        (h * θ) • f t₁ (y₀ + (h * (1 - θ)) • f t₀ y₀ u₀ +
          (h * θ) • f t₁ (y₀ + (h * (1 - θ)) • f t₀ y₀ u₀) u₁) u₁ := by rfl

/-- Derivation of `delayThetaStep` as the three-term NIM partial sum `nimPartialSum f₀ 0 N 3`
applied to the implicit $\theta$-step equation with $f_0 = y_0 + h(1 - \theta) f(t_0, y_0, u_0)$,
$L = 0$, and $N(u) = h \theta f(t_1, u, u_1)$. -/
theorem delayThetaStep_eq_nimPartialSum_three (f : ℝ → E → E → E) (h θ t₀ t₁ : ℝ)
    (y₀ u₀ u₁ : E) :
    delayThetaStep f h θ t₀ t₁ y₀ u₀ u₁ =
      nimPartialSum (y₀ + (h * (1 - θ)) • f t₀ y₀ u₀) 0 (fun u ↦ (h * θ) • f t₁ u u₁) 3 := by
  rw [nimPartialSum_three_of_zero]
  rfl

/-- Full discrete trajectory $\{y_n\}_{n \in \mathbb{N}}$ of the NIM $\theta$-method family with
initial history `φ`, uniform step size `h`, integer delay multiple `m` ($\tau = m h$), and
parameter `θ`. -/
def delayThetaSeq (f : ℝ → E → E → E) (φ : ℝ → E) (h : ℝ) (m : ℕ) (θ : ℝ) : ℕ → E
  | 0 => φ 0
  | n + 1 =>
    let yn := delayThetaSeq f φ h m θ n
    let un :=
      if _ : m ≤ n then delayThetaSeq f φ h m θ (n - m)
      else φ ((n : ℝ) * h - (m : ℝ) * h)
    let un1 :=
      if _ : 0 < m ∧ m ≤ n + 1 then delayThetaSeq f φ h m θ (n + 1 - m)
      else φ (((n + 1 : ℕ) : ℝ) * h - (m : ℝ) * h)
    delayThetaStep f h θ (gridTime h n) (gridTime h (n + 1)) yn un un1

/-- Definitional unfolding of `delayThetaSeq` at `n + 1`. -/
lemma delayThetaSeq_def (f : ℝ → E → E → E) (φ : ℝ → E) (h : ℝ) (m : ℕ) (θ : ℝ) (n : ℕ) :
    delayThetaSeq f φ h m θ (n + 1) =
      delayThetaStep f h θ (gridTime h n) (gridTime h (n + 1)) (delayThetaSeq f φ h m θ n)
        (if m ≤ n then delayThetaSeq f φ h m θ (n - m) else φ ((n : ℝ) * h - (m : ℝ) * h))
        (if 0 < m ∧ m ≤ n + 1 then delayThetaSeq f φ h m θ (n + 1 - m)
          else φ (((n + 1 : ℕ) : ℝ) * h - (m : ℝ) * h)) := by
  conv_lhs => rw [delayThetaSeq]
  simp only [dite_eq_ite]

/-- Initial value `delayThetaSeq f φ h m θ 0 = φ 0`. -/
@[simp, grind =] lemma delayThetaSeq_zero (f : ℝ → E → E → E) (φ : ℝ → E) (h : ℝ) (m : ℕ)
    (θ : ℝ) : delayThetaSeq f φ h m θ 0 = φ 0 := by
  rw [delayThetaSeq]

/-- Step recurrence of `delayThetaSeq` for strictly positive delay index `0 < m`: advances from
`n` to `n + 1` via `delayThetaStep` evaluated at `delayApprox` at `n` and `n + 1`. -/
@[simp, grind =] theorem delayThetaSeq_succ (f : ℝ → E → E → E) (φ : ℝ → E) (h : ℝ) {m : ℕ}
    (hm : 0 < m) (θ : ℝ) (n : ℕ) :
    delayThetaSeq f φ h m θ (n + 1) =
      delayThetaStep f h θ (gridTime h n) (gridTime h (n + 1)) (delayThetaSeq f φ h m θ n)
        (delayApprox φ h m (delayThetaSeq f φ h m θ) n)
        (delayApprox φ h m (delayThetaSeq f φ h m θ) (n + 1)) := by
  rw [delayThetaSeq_def, delayApprox_def, delayApprox_def]
  have hcond : (0 < m ∧ m ≤ n + 1) ↔ m ≤ n + 1 := and_iff_right hm
  simp only [hcond]

/-- Specialization of `delayThetaK2` at `θ = 1` (improved implicit Euler stage $k_2$). -/
@[simp, grind =] theorem delayThetaK2_one (f : ℝ → E → E → E) (h t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaK2 f h 1 t₀ t₁ y₀ u₀ u₁ = f t₁ y₀ u₁ := by
  simp [delayThetaK2]

/-- Specialization of `delayThetaK3` at `θ = 1` (improved implicit Euler stage $k_3$). -/
@[simp, grind =] theorem delayThetaK3_one (f : ℝ → E → E → E) (h t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaK3 f h 1 t₀ t₁ y₀ u₀ u₁ = f t₁ (y₀ + h • f t₁ y₀ u₁) u₁ := by
  simp [delayThetaK3, delayThetaK2]

/-- Case 1 (`θ = 1`, improved implicit Euler method):
`delayThetaStep f h 1 t₀ t₁ y₀ u₀ u₁ = y₀ + h • f t₁ (y₀ + h • f t₁ y₀ u₁) u₁`. -/
@[simp, grind =] theorem delayThetaStep_one (f : ℝ → E → E → E) (h t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaStep f h 1 t₀ t₁ y₀ u₀ u₁ = y₀ + h • f t₁ (y₀ + h • f t₁ y₀ u₁) u₁ := by
  simp [delayThetaStep, delayThetaK3, delayThetaK2]

/-- Specialization of `delayThetaK2` at `θ = 1 / 2` (improved trapezoidal stage $k_2$). -/
theorem delayThetaK2_half (f : ℝ → E → E → E) (h t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaK2 f h (1 / 2) t₀ t₁ y₀ u₀ u₁ = f t₁ (y₀ + (h / 2) • f t₀ y₀ u₀) u₁ := by
  rw [delayThetaK2_def, delayThetaK1_def]
  have h12 : h * (1 - (1 / 2 : ℝ)) = h / 2 := by ring
  rw [h12]

/-- Specialization of `delayThetaK3` at `θ = 1 / 2` (improved trapezoidal stage $k_3$). -/
theorem delayThetaK3_half (f : ℝ → E → E → E) (h t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaK3 f h (1 / 2) t₀ t₁ y₀ u₀ u₁ =
      f t₁ (y₀ + (h / 2) • f t₀ y₀ u₀ +
        (h / 2) • f t₁ (y₀ + (h / 2) • f t₀ y₀ u₀) u₁) u₁ := by
  rw [delayThetaK3_def, delayThetaK2_half, delayThetaK1_def]
  have h1 : h * (1 - (1 / 2 : ℝ)) = h / 2 := by ring
  have h2 : h * (1 / 2 : ℝ) = h / 2 := by ring
  rw [h1, h2]

/-- Case 2 (`θ = 1 / 2`, improved trapezoidal rule):
`y₁ = y₀ + (h / 2) • k₁ + (h / 2) • k₃`. -/
theorem delayThetaStep_half (f : ℝ → E → E → E) (h t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaStep f h (1 / 2) t₀ t₁ y₀ u₀ u₁ =
      y₀ + (h / 2) • f t₀ y₀ u₀ +
        (h / 2) • f t₁ (y₀ + (h / 2) • f t₀ y₀ u₀ +
          (h / 2) • f t₁ (y₀ + (h / 2) • f t₀ y₀ u₀) u₁) u₁ := by
  rw [delayThetaStep_def, delayThetaK3_half, delayThetaK1_def]
  have h1 : h * (1 - (1 / 2 : ℝ)) = h / 2 := by ring
  have h2 : h * (1 / 2 : ℝ) = h / 2 := by ring
  rw [h1, h2]

/-- Specialization of `delayThetaK2` at `θ = 0`. -/
@[simp, grind =] theorem delayThetaK2_zero (f : ℝ → E → E → E) (h t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaK2 f h 0 t₀ t₁ y₀ u₀ u₁ = f t₁ (y₀ + h • f t₀ y₀ u₀) u₁ := by
  simp [delayThetaK2, delayThetaK1]

/-- Specialization of `delayThetaK3` at `θ = 0` (coincides with `delayThetaK2_zero`). -/
@[simp, grind =] theorem delayThetaK3_zero (f : ℝ → E → E → E) (h t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaK3 f h 0 t₀ t₁ y₀ u₀ u₁ = f t₁ (y₀ + h • f t₀ y₀ u₀) u₁ := by
  simp [delayThetaK3, delayThetaK1]

/-- Case 3 (`θ = 0`, explicit Euler method for DDEs):
`delayThetaStep f h 0 t₀ t₁ y₀ u₀ u₁ = y₀ + h • f t₀ y₀ u₀`. -/
@[simp, grind =] theorem delayThetaStep_zero (f : ℝ → E → E → E) (h t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaStep f h 0 t₀ t₁ y₀ u₀ u₁ = y₀ + h • f t₀ y₀ u₀ := by
  simp [delayThetaStep, delayThetaK1]

/-- Specialization of `delayThetaK2` at `θ = 3 / 4`. -/
theorem delayThetaK2_three_quarters (f : ℝ → E → E → E) (h t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaK2 f h (3 / 4) t₀ t₁ y₀ u₀ u₁ = f t₁ (y₀ + (h / 4) • f t₀ y₀ u₀) u₁ := by
  rw [delayThetaK2_def, delayThetaK1_def]
  have h14 : h * (1 - (3 / 4 : ℝ)) = h / 4 := by ring
  rw [h14]

/-- Specialization of `delayThetaK3` at `θ = 3 / 4`. -/
theorem delayThetaK3_three_quarters (f : ℝ → E → E → E) (h t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaK3 f h (3 / 4) t₀ t₁ y₀ u₀ u₁ =
      f t₁ (y₀ + (h / 4) • f t₀ y₀ u₀ +
        (3 * h / 4) • f t₁ (y₀ + (h / 4) • f t₀ y₀ u₀) u₁) u₁ := by
  rw [delayThetaK3_def, delayThetaK2_three_quarters, delayThetaK1_def]
  have h14 : h * (1 - (3 / 4 : ℝ)) = h / 4 := by ring
  have h34 : h * (3 / 4 : ℝ) = 3 * h / 4 := by ring
  rw [h14, h34]

/-- Case 4 (`θ = 3 / 4`):
`y₁ = y₀ + (h / 4) • k₁ + (3 * h / 4) • k₃`. -/
theorem delayThetaStep_three_quarters (f : ℝ → E → E → E) (h t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaStep f h (3 / 4) t₀ t₁ y₀ u₀ u₁ =
      y₀ + (h / 4) • f t₀ y₀ u₀ +
        (3 * h / 4) • f t₁ (y₀ + (h / 4) • f t₀ y₀ u₀ +
          (3 * h / 4) • f t₁ (y₀ + (h / 4) • f t₀ y₀ u₀) u₁) u₁ := by
  rw [delayThetaStep_def, delayThetaK3_three_quarters, delayThetaK1_def]
  have h14 : h * (1 - (3 / 4 : ℝ)) = h / 4 := by ring
  have h34 : h * (3 / 4 : ℝ) = 3 * h / 4 := by ring
  rw [h14, h34]

/-- ODE reduction of `delayThetaStep`: when `f` is independent of its delayed state argument
(`∀ t y u, f t y u = g t y`), `delayThetaStep` ignores `u₀, u₁` and reduces to the non-delayed
three-term NIM $\theta$-step for $y' = g(t, y)$. -/
theorem delayThetaStep_of_delay_indep {f : ℝ → E → E → E} {g : ℝ → E → E}
    (hf : ∀ t : ℝ, ∀ y u : E, f t y u = g t y) (h θ t₀ t₁ : ℝ) (y₀ u₀ u₁ : E) :
    delayThetaStep f h θ t₀ t₁ y₀ u₀ u₁ =
      y₀ + (h * (1 - θ)) • g t₀ y₀ +
        (h * θ) • g t₁ (y₀ + (h * (1 - θ)) • g t₀ y₀ +
          (h * θ) • g t₁ (y₀ + (h * (1 - θ)) • g t₀ y₀)) := by
  simp [delayThetaStep_eq_expanded, hf]

end DelayThetaMethod

/-! ### Non-Runge–Kutta Butcher Tableau Representation -/

section Tableau

/-- The explicit 3-stage Butcher tableau associated with the NIM $\theta$-method family:
matrix `[[0, 0, 0], [1 - θ, 0, 0], [1 - θ, θ, 0]]`, weights `![1 - θ, 0, θ]`, and nodes
`![0, 1, 1]`. -/
def nimThetaTableau (θ : ℝ) : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 - θ
    | 2, 0 => 1 - θ
    | 2, 1 => θ
    | _, _ => 0
  weights := ![1 - θ, 0, θ]
  nodes := ![0, 1, 1]

/-- Definitional unfolding of `nimThetaTableau`. -/
lemma nimThetaTableau_def (θ : ℝ) :
    nimThetaTableau θ =
      ⟨Matrix.of fun i j ↦
        match i.1, j.1 with | 1, 0 => 1 - θ | 2, 0 => 1 - θ | 2, 1 => θ | _, _ => 0,
      ![1 - θ, 0, θ], ![0, 1, 1]⟩ := by rfl

/-- Upper-triangular entries `i ≤ j` of `(nimThetaTableau θ).matrix` vanish. -/
@[simp, grind =] lemma nimThetaTableau_matrix_of_le (θ : ℝ) {i j : Fin 3} (hij : i ≤ j) :
    (nimThetaTableau θ).matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [nimThetaTableau]

/-- Subdiagonal entry `a_{1,0} = 1 - θ` of `nimThetaTableau θ`. -/
@[simp, grind =] lemma nimThetaTableau_matrix_one_zero (θ : ℝ) :
    (nimThetaTableau θ).matrix 1 0 = 1 - θ := by rfl

/-- Subdiagonal entry `a_{2,0} = 1 - θ` of `nimThetaTableau θ`. -/
@[simp, grind =] lemma nimThetaTableau_matrix_two_zero (θ : ℝ) :
    (nimThetaTableau θ).matrix 2 0 = 1 - θ := by rfl

/-- Subdiagonal entry `a_{2,1} = θ` of `nimThetaTableau θ`. -/
@[simp, grind =] lemma nimThetaTableau_matrix_two_one (θ : ℝ) :
    (nimThetaTableau θ).matrix 2 1 = θ := by rfl

/-- First quadrature weight `b_0 = 1 - θ` of `nimThetaTableau θ`. -/
@[simp, grind =] lemma nimThetaTableau_weights_zero (θ : ℝ) :
    (nimThetaTableau θ).weights 0 = 1 - θ := by rfl

/-- Second quadrature weight `b_1 = 0` of `nimThetaTableau θ`. -/
@[simp, grind =] lemma nimThetaTableau_weights_one (θ : ℝ) :
    (nimThetaTableau θ).weights 1 = 0 := by rfl

/-- Third quadrature weight `b_2 = θ` of `nimThetaTableau θ`. -/
@[simp, grind =] lemma nimThetaTableau_weights_two (θ : ℝ) :
    (nimThetaTableau θ).weights 2 = θ := by rfl

/-- First stage node `c_0 = 0` of `nimThetaTableau θ`. -/
@[simp, grind =] lemma nimThetaTableau_nodes_zero (θ : ℝ) :
    (nimThetaTableau θ).nodes 0 = 0 := by rfl

/-- Second stage node `c_1 = 1` of `nimThetaTableau θ`. -/
@[simp, grind =] lemma nimThetaTableau_nodes_one (θ : ℝ) :
    (nimThetaTableau θ).nodes 1 = 1 := by rfl

/-- Third stage node `c_2 = 1` of `nimThetaTableau θ`. -/
@[simp, grind =] lemma nimThetaTableau_nodes_two (θ : ℝ) :
    (nimThetaTableau θ).nodes 2 = 1 := by rfl

/-- `nimThetaTableau θ` is strictly lower-triangular (`ButcherTableau.IsExplicit`) for every
`θ : ℝ`. -/
theorem nimThetaTableau_isExplicit (θ : ℝ) : (nimThetaTableau θ).IsExplicit :=
  ButcherTableau.isExplicit_iff.mpr fun _ _ hij ↦ nimThetaTableau_matrix_of_le θ hij

/-- `nimThetaTableau θ` satisfies the classical order-1 weight sum condition
$\sum_i b_i = (1 - \theta) + 0 + \theta = 1$ for every `θ : ℝ`. -/
theorem nimThetaTableau_isOrderOne (θ : ℝ) : (nimThetaTableau θ).IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_three]
  simp

/-- `nimThetaTableau θ` satisfies the classical order-2 conditions if and only if `θ = 1 / 2`. -/
theorem nimThetaTableau_isOrderTwo_iff (θ : ℝ) :
    (nimThetaTableau θ).IsOrderTwo ↔ θ = 1 / 2 := by
  rw [ButcherTableau.isOrderTwo_iff, and_iff_right (nimThetaTableau_isOrderOne θ),
    Fin.sum_univ_three]
  norm_num

/-- Non-Runge–Kutta characterization: `nimThetaTableau θ` satisfies the Runge–Kutta row-sum
node-consistency condition $c_i = \sum_j a_{ij}$ for all stages if and only if `θ = 0` (at stage
index `1`, $c_1 = 1$ whereas $\sum_j a_{1j} = 1 - \theta$). -/
@[grind =] theorem nimThetaTableau_isNodeConsistent_iff (θ : ℝ) :
    (nimThetaTableau θ).IsNodeConsistent ↔ θ = 0 := by
  rw [ButcherTableau.isNodeConsistent_iff]
  constructor
  · intro h
    have h1 := h 1
    rw [Fin.sum_univ_three] at h1
    simp at h1
    linarith
  · rintro rfl i
    fin_cases i <;> simp [Fin.sum_univ_three]

/-- For a non-delayed ODE vector field `g : ℝ → E → E` and `t₁ = t₀ + h`, the non-autonomous
explicit tableau step `(nimThetaTableau θ).explicitStepNonauto g t₀ h y₀` coincides with
`delayThetaStep (fun t y _ ↦ g t y) h θ t₀ t₁ y₀ u₀ u₁`. -/
theorem nimThetaTableau_explicitStepNonauto_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : ℝ → E → E) (h θ t₀ : ℝ) {t₁ : ℝ} (ht₁ : t₁ = t₀ + h) (y₀ u₀ u₁ : E) :
    (nimThetaTableau θ).explicitStepNonauto g t₀ h y₀ =
      delayThetaStep (fun t y _ ↦ g t y) h θ t₀ t₁ y₀ u₀ u₁ := by
  subst ht₁
  have hY0 : (nimThetaTableau θ).explicitStagesNonauto g t₀ h y₀ 0 = y₀ :=
    (nimThetaTableau θ).explicitStagesNonauto_zero g t₀ h y₀
  have hY1 : (nimThetaTableau θ).explicitStagesNonauto g t₀ h y₀ 1 =
      y₀ + (h * (1 - θ)) • g t₀ y₀ := by
    rw [(nimThetaTableau θ).explicitStagesNonauto_apply g t₀ h y₀ 1, Fin.sum_univ_three]
    simp [hY0, smul_smul]
  have hY2 : (nimThetaTableau θ).explicitStagesNonauto g t₀ h y₀ 2 =
      y₀ + (h * (1 - θ)) • g t₀ y₀ +
        (h * θ) • g (t₀ + h) (y₀ + (h * (1 - θ)) • g t₀ y₀) := by
    rw [(nimThetaTableau θ).explicitStagesNonauto_apply g t₀ h y₀ 2, Fin.sum_univ_three]
    simp [hY0, hY1, smul_add, smul_smul, add_assoc]
  rw [(nimThetaTableau θ).explicitStepNonauto_eq_add_smul g t₀ h y₀, Fin.sum_univ_three]
  simp [hY0, hY2, delayThetaStep_eq_expanded, smul_add, smul_smul, add_assoc]

/-- ODE reduction of `delayThetaSeq`: when `f` is independent of its delayed state argument
(`∀ t y u, f t y u = g t y`), `delayThetaSeq f φ h m θ` is independent of the delay index `m` and
past history `φ` on `(-∞, 0)` and satisfies the pure ODE recurrence generated by
`(nimThetaTableau θ).explicitStepNonauto g`. -/
theorem delayThetaSeq_of_delay_indep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : ℝ → E → E → E} {g : ℝ → E → E} (hf : ∀ t : ℝ, ∀ y u : E, f t y u = g t y)
    (φ : ℝ → E) (h : ℝ) (m : ℕ) (θ : ℝ) (n : ℕ) :
    delayThetaSeq f φ h m θ (n + 1) =
      (nimThetaTableau θ).explicitStepNonauto g (gridTime h n) h (delayThetaSeq f φ h m θ n) := by
  rw [delayThetaSeq_def,
    delayThetaStep_of_delay_indep hf,
    nimThetaTableau_explicitStepNonauto_eq g h θ (gridTime h n) (gridTime_succ h n)
      (delayThetaSeq f φ h m θ n) 0 0,
    delayThetaStep_eq_expanded]

end Tableau

/-! ### Finite-Dimensional Systems of Delay Differential Equations -/

section VectorSystems

/-- Coordinatewise formula for `delayApprox` on `Fin d → ℝ`. -/
theorem delayApprox_pi {d : ℕ} (φ : ℝ → Fin d → ℝ) (h : ℝ) (m : ℕ) (y : ℕ → Fin d → ℝ)
    (n : ℕ) (i : Fin d) :
    delayApprox φ h m y n i = delayApprox (fun t ↦ φ t i) h m (fun k ↦ y k i) n := by
  by_cases hmn : m ≤ n
  · simp [hmn]
  · simp [lt_of_not_ge hmn]

/-- Coordinatewise formula for the first stage $k_{1,i} = f_i(t_0, \bar y_0, \bar u_0)$ of a
$d$-dimensional system of delay differential equations. -/
@[simp, grind =] theorem delayThetaK1_pi {d : ℕ}
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (t₀ : ℝ) (y₀ u₀ : Fin d → ℝ)
    (i : Fin d) :
    delayThetaK1 f t₀ y₀ u₀ i = f t₀ y₀ u₀ i := by rfl

/-- Coordinatewise formula for the second stage
$k_{2,i} = f_i(t_1, \bar y_0 + h(1 - \theta)\bar k_1, \bar u_1)$ of a $d$-dimensional system of
delay differential equations. -/
@[simp, grind =] theorem delayThetaK2_pi {d : ℕ}
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (h θ t₀ t₁ : ℝ)
    (y₀ u₀ u₁ : Fin d → ℝ) (i : Fin d) :
    delayThetaK2 f h θ t₀ t₁ y₀ u₀ u₁ i =
      f t₁ (fun j ↦ y₀ j + h * (1 - θ) * delayThetaK1 f t₀ y₀ u₀ j) u₁ i := by rfl

/-- Coordinatewise formula for the third stage
$k_{3,i} = f_i(t_1, \bar y_0 + h(1 - \theta)\bar k_1 + h\theta\bar k_2, \bar u_1)$ of a
$d$-dimensional system of delay differential equations. -/
@[simp, grind =] theorem delayThetaK3_pi {d : ℕ}
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (h θ t₀ t₁ : ℝ)
    (y₀ u₀ u₁ : Fin d → ℝ) (i : Fin d) :
    delayThetaK3 f h θ t₀ t₁ y₀ u₀ u₁ i =
      f t₁ (fun j ↦ y₀ j + h * (1 - θ) * delayThetaK1 f t₀ y₀ u₀ j +
        h * θ * delayThetaK2 f h θ t₀ t₁ y₀ u₀ u₁ j) u₁ i := by rfl

/-- Coordinatewise formula for the NIM $\theta$-method step
$y_{1,i} = y_{0,i} + h(1 - \theta) k_{1,i} + h \theta k_{3,i}$ of a $d$-dimensional system of
delay differential equations. -/
@[simp, grind =] theorem delayThetaStep_pi {d : ℕ}
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (h θ t₀ t₁ : ℝ)
    (y₀ u₀ u₁ : Fin d → ℝ) (i : Fin d) :
    delayThetaStep f h θ t₀ t₁ y₀ u₀ u₁ i =
      y₀ i + h * (1 - θ) * delayThetaK1 f t₀ y₀ u₀ i +
        h * θ * delayThetaK3 f h θ t₀ t₁ y₀ u₀ u₁ i := by rfl

end VectorSystems

end Papers.arxiv_2102_06925

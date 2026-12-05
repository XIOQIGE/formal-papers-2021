module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Chan Choi, "Counter-terrorism analysis
   using cooperative game theory", arXiv:2101.01079, https://arxiv.org/abs/2101.01079. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.Bargaining
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.Topology

/-!
# Cooperative Solution Concepts for Finite Two-Player Bimatrix Games

This module formalizes the general two-player cooperative game-theoretic solution concepts and
existence/uniqueness theorem developed in Sung Chan Choi, *"Counter-terrorism analysis using
cooperative game theory"* (`arXiv:2101.01079`, Section 1):

- **Transferable-utility (TU) bimatrix solution** (`tuMaxSum`, `tuDisagreement`,
  `tuMidpointSolution`, `tuMidpointSolution_eq_equalSurplusAlloc`): for a finite bimatrix game
  $(A, B)$, the maximal joint payoff $\sigma = \max_{i,j} (A_{ij} + B_{ij})$, disagreement payoff
  $D = (p^\top A q, p^\top B q)$, and equal-surplus midpoint
  $\varphi^* = ((\sigma + \delta)/2, (\sigma - \delta)/2)$ where $\delta = \mathrm{Val}(A - B)$.
- **Non-transferable-utility (NTU) feasible payoff set** (`ntuFeasibleSet`,
  `convex_ntuFeasibleSet`, `isCompact_ntuFeasibleSet`, `purePayoff_mem_ntuFeasibleSet`,
  `isBargainingProblem_ntuFeasibleSet`): the convex hull in $\mathbb{R}^2$ (`Fin 2 → ℝ`) of the
  pure-strategy payoff pairs $\{(A_{ij}, B_{ij})\}$, shown to be compact and convex.
- **Planar Nash bargaining uniqueness and existence** (`nashProduct_midpoint_gt_of_ne`,
  `existsUnique_isNashBargainingSol_planar`): the paper's midpoint strict-improvement inequality
  showing that a convex planar bargaining set cannot admit two distinct maximizers of
  $(u - u^*)(v - v^*)$ with $u > u^*$ and $v > v^*$, together with full existence and uniqueness.
- **Lambda-transfer NTU approach** (`lambdaTransferMatrix`, `lambdaTransferSolution`): rescaling
  Player 1's payoffs by $\lambda > 0$ and mapping the transferred TU solution back via
  $\varphi(\lambda) = ((\sigma(\lambda) + \delta(\lambda))/(2\lambda),
  (\sigma(\lambda) - \delta(\lambda))/2)$.

## Main declarations

- `Papers.arxiv_2101_01079.tuMaxSum`
- `Papers.arxiv_2101_01079.tuDisagreement`
- `Papers.arxiv_2101_01079.tuMidpointSolution`
- `Papers.arxiv_2101_01079.tuMidpointSolution_eq_equalSurplusAlloc`
- `Papers.arxiv_2101_01079.ntuFeasibleSet`
- `Papers.arxiv_2101_01079.convex_ntuFeasibleSet`
- `Papers.arxiv_2101_01079.isCompact_ntuFeasibleSet`
- `Papers.arxiv_2101_01079.nashProduct_midpoint_gt_of_ne`
- `Papers.arxiv_2101_01079.existsUnique_isNashBargainingSol_planar`
- `Papers.arxiv_2101_01079.lambdaTransferMatrix`
- `Papers.arxiv_2101_01079.lambdaTransferSolution`

## Source correspondence

- `main.tex` lines 70–83 (`subsection{TU solution}`): `tuMaxSum`, `tuDisagreement`,
  `tuMidpointSolution`, `tuMidpointSolution_eq_equalSurplusAlloc`.
- `main.tex` lines 114–136 (`subsection{NTU solution based on the Nash Bargaining Model}`,
  `thm` at lines 118–124): `ntuFeasibleSet`, `convex_ntuFeasibleSet`, `isCompact_ntuFeasibleSet`,
  `nashProduct_midpoint_gt_of_ne`, `existsUnique_isNashBargainingSol_planar`.
- `main.tex` lines 200–210 (`subsection{NTU solution based on the lambda transfer approach}`,
  `\eqref{varphi(lambda)}`): `lambdaTransferMatrix`, `lambdaTransferSolution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_01079

section BimatrixDefinitions

variable {m n : ℕ}

/-- Maximal joint payoff $\sigma = \max_{i,j} (A_{ij} + B_{ij})$ over all pure strategy pairs of
a finite bimatrix game $(A, B)$ with nonempty action sets (`NeZero m`, `NeZero n`). -/
def tuMaxSum [NeZero m] [NeZero n] (A B : Fin m → Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ij : Fin m × Fin n ↦ A ij.1 ij.2 + B ij.1 ij.2

/-- Definitional equality for `tuMaxSum`. -/
theorem tuMaxSum_def [NeZero m] [NeZero n] (A B : Fin m → Fin n → ℝ) :
    tuMaxSum A B =
      Finset.univ.sup' Finset.univ_nonempty fun ij : Fin m × Fin n ↦ A ij.1 ij.2 + B ij.1 ij.2 :=
  rfl

/-- Every pure-strategy payoff sum $A_{ij} + B_{ij}$ is bounded above by `tuMaxSum A B`. -/
theorem add_le_tuMaxSum [NeZero m] [NeZero n] (A B : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    A i j + B i j ≤ tuMaxSum A B :=
  Finset.le_sup' (fun ij : Fin m × Fin n ↦ A ij.1 ij.2 + B ij.1 ij.2) (Finset.mem_univ (i, j))

/-- Characterization of `tuMaxSum A B = c` via a global upper bound and an attaining cell. -/
theorem tuMaxSum_eq_of_le_of_exists [NeZero m] [NeZero n] {A B : Fin m → Fin n → ℝ} {c : ℝ}
    (hle : ∀ i j, A i j + B i j ≤ c) (hex : ∃ i j, A i j + B i j = c) :
    tuMaxSum A B = c := by
  refine le_antisymm ?_ ?_
  · rw [tuMaxSum_def, Finset.sup'_le_iff]
    intro ij _
    exact hle ij.1 ij.2
  · obtain ⟨i, j, hij⟩ := hex
    exact hij ▸ add_le_tuMaxSum A B i j

/-- Disagreement payoff pair $D = (p^\top A q, p^\top B q) \in \mathbb{R}^2$ generated by mixed
threat strategies $p \in \Delta(\mathrm{Fin}\,m)$ and $q \in \Delta(\mathrm{Fin}\,n)$. -/
noncomputable def tuDisagreement (A B : Fin m → Fin n → ℝ)
    (p : Convexity.StdSimplex ℝ (Fin m)) (q : Convexity.StdSimplex ℝ (Fin n)) : Fin 2 → ℝ :=
  ![GameTheory.matrixBilinearPayoff A p q, GameTheory.matrixBilinearPayoff B p q]

/-- Definitional equality for `tuDisagreement`. -/
theorem tuDisagreement_def (A B : Fin m → Fin n → ℝ)
    (p : Convexity.StdSimplex ℝ (Fin m)) (q : Convexity.StdSimplex ℝ (Fin n)) :
    tuDisagreement A B p q =
      ![GameTheory.matrixBilinearPayoff A p q, GameTheory.matrixBilinearPayoff B p q] :=
  rfl

/-- Player 1's disagreement payoff coordinate `tuDisagreement A B p q 0`. -/
@[simp]
theorem tuDisagreement_zero (A B : Fin m → Fin n → ℝ)
    (p : Convexity.StdSimplex ℝ (Fin m)) (q : Convexity.StdSimplex ℝ (Fin n)) :
    tuDisagreement A B p q 0 = GameTheory.matrixBilinearPayoff A p q :=
  rfl

/-- Player 2's disagreement payoff coordinate `tuDisagreement A B p q 1`. -/
@[simp]
theorem tuDisagreement_one (A B : Fin m → Fin n → ℝ)
    (p : Convexity.StdSimplex ℝ (Fin m)) (q : Convexity.StdSimplex ℝ (Fin n)) :
    tuDisagreement A B p q 1 = GameTheory.matrixBilinearPayoff B p q :=
  rfl

/-- Transferable-utility midpoint allocation
$\varphi^* = ((\sigma + \delta)/2, (\sigma - \delta)/2)$ for total surplus $\sigma$ and zero-sum
threat value $\delta = \mathrm{Val}(A - B)$. -/
noncomputable def tuMidpointSolution (σ δ : ℝ) : Fin 2 → ℝ :=
  ![(σ + δ) / 2, (σ - δ) / 2]

/-- Definitional equality for `tuMidpointSolution`. -/
theorem tuMidpointSolution_def (σ δ : ℝ) :
    tuMidpointSolution σ δ = ![(σ + δ) / 2, (σ - δ) / 2] :=
  rfl

/-- Player 1's coordinate of `tuMidpointSolution σ δ`. -/
@[simp]
theorem tuMidpointSolution_zero (σ δ : ℝ) :
    tuMidpointSolution σ δ 0 = (σ + δ) / 2 :=
  rfl

/-- Player 2's coordinate of `tuMidpointSolution σ δ`. -/
@[simp]
theorem tuMidpointSolution_one (σ δ : ℝ) :
    tuMidpointSolution σ δ 1 = (σ - δ) / 2 :=
  rfl

/-- When $\delta = D_0 - D_1$, the transferable-utility midpoint formula
$((\sigma + \delta)/2, (\sigma - \delta)/2)$ coincides with `GameTheory.equalSurplusAlloc D σ`. -/
theorem tuMidpointSolution_eq_equalSurplusAlloc (D : Fin 2 → ℝ) (σ : ℝ) :
    tuMidpointSolution σ (D 0 - D 1) = GameTheory.equalSurplusAlloc D σ := by
  ext i
  fin_cases i
  · simp [GameTheory.equalSurplusAlloc_apply]
    ring
  · simp [GameTheory.equalSurplusAlloc_apply]
    ring

/-- The non-transferable-utility (NTU) feasible payoff set $S \subseteq \mathbb{R}^2$ (`Fin 2 → ℝ`)
of a finite bimatrix game $(A, B)$, defined as the convex hull of the pure-strategy payoff pairs
$\{(A_{ij}, B_{ij})\}$. -/
def ntuFeasibleSet (A B : Fin m → Fin n → ℝ) : Set (Fin 2 → ℝ) :=
  convexHull ℝ (Set.range fun ij : Fin m × Fin n ↦ ![A ij.1 ij.2, B ij.1 ij.2])

/-- Definitional equality for `ntuFeasibleSet`. -/
theorem ntuFeasibleSet_def (A B : Fin m → Fin n → ℝ) :
    ntuFeasibleSet A B =
      convexHull ℝ (Set.range fun ij : Fin m × Fin n ↦ ![A ij.1 ij.2, B ij.1 ij.2]) :=
  rfl

/-- The NTU feasible payoff set `ntuFeasibleSet A B` is convex over `ℝ`. -/
theorem convex_ntuFeasibleSet (A B : Fin m → Fin n → ℝ) :
    Convex ℝ (ntuFeasibleSet A B) :=
  convex_convexHull ℝ _

/-- The NTU feasible payoff set `ntuFeasibleSet A B` is compact in `Fin 2 → ℝ`. -/
theorem isCompact_ntuFeasibleSet (A B : Fin m → Fin n → ℝ) :
    IsCompact (ntuFeasibleSet A B) :=
  (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)

/-- Every pure-strategy payoff pair `![A i j, B i j]` lies in `ntuFeasibleSet A B`. -/
theorem purePayoff_mem_ntuFeasibleSet (A B : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    ![A i j, B i j] ∈ ntuFeasibleSet A B :=
  subset_convexHull ℝ _ ⟨(i, j), rfl⟩

/-- If `ntuFeasibleSet A B` admits a point strictly dominating disagreement vector `d`, then
`(ntuFeasibleSet A B, d)` is a regular Nash bargaining problem
(`GameTheory.IsBargainingProblem`). -/
theorem isBargainingProblem_ntuFeasibleSet {A B : Fin m → Fin n → ℝ} {d : Fin 2 → ℝ}
    (hstrict : ∃ x₀ ∈ ntuFeasibleSet A B, ∀ k, d k < x₀ k) :
    GameTheory.IsBargainingProblem (ntuFeasibleSet A B) d :=
  ⟨isCompact_ntuFeasibleSet A B, convex_ntuFeasibleSet A B, hstrict⟩

/-- Rescaled payoff matrix $\lambda A$ for Player 1 under utility exchange rate $\lambda > 0$
in the $\lambda$-transfer approach. -/
def lambdaTransferMatrix (lam : ℝ) (A : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) : ℝ :=
  lam * A i j

/-- Definitional equality for `lambdaTransferMatrix`. -/
theorem lambdaTransferMatrix_def (lam : ℝ) (A : Fin m → Fin n → ℝ) :
    lambdaTransferMatrix lam A = fun i j ↦ lam * A i j :=
  rfl

/-- Entrywise evaluation of `lambdaTransferMatrix`. -/
@[simp]
theorem lambdaTransferMatrix_apply (lam : ℝ) (A : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    lambdaTransferMatrix lam A i j = lam * A i j :=
  rfl

/-- Candidate NTU payoff vector
$\varphi(\lambda) = ((\sigma(\lambda) + \delta(\lambda))/(2\lambda),
(\sigma(\lambda) - \delta(\lambda))/2)$ produced by the $\lambda$-transfer approach. -/
noncomputable def lambdaTransferSolution (lam σ δ : ℝ) : Fin 2 → ℝ :=
  ![(σ + δ) / (2 * lam), (σ - δ) / 2]

/-- Definitional equality for `lambdaTransferSolution`. -/
theorem lambdaTransferSolution_def (lam σ δ : ℝ) :
    lambdaTransferSolution lam σ δ = ![(σ + δ) / (2 * lam), (σ - δ) / 2] :=
  rfl

/-- Player 1's coordinate of `lambdaTransferSolution lam σ δ`. -/
@[simp]
theorem lambdaTransferSolution_zero (lam σ δ : ℝ) :
    lambdaTransferSolution lam σ δ 0 = (σ + δ) / (2 * lam) :=
  rfl

/-- Player 2's coordinate of `lambdaTransferSolution lam σ δ`. -/
@[simp]
theorem lambdaTransferSolution_one (lam σ δ : ℝ) :
    lambdaTransferSolution lam σ δ 1 = (σ - δ) / 2 :=
  rfl

end BimatrixDefinitions

section PlanarNashBargaining

/-- **Midpoint strict-improvement identity for the planar Nash product**: for any two distinct
points $x_1 \ne x_2$ in a convex set $S \subseteq \mathbb{R}^2$ (`Fin 2 → ℝ`) strictly dominating
$d$ with equal Nash product $M = (x_1(0) - d(0))(x_1(1) - d(1)) = (x_2(0) - d(0))(x_2(1) - d(1))$,
their midpoint $x = \frac{1}{2} x_1 + \frac{1}{2} x_2 \in S$ satisfies
$(x(0) - d(0))(x(1) - d(1)) = M + \frac{(x_1(0) - x_2(0))(x_2(1) - x_1(1))}{4} > M$. -/
theorem nashProduct_midpoint_gt_of_ne {S : Set (Fin 2 → ℝ)} (hconv : Convex ℝ S)
    {d x₁ x₂ : Fin 2 → ℝ} (hx₁S : x₁ ∈ S) (hx₂S : x₂ ∈ S)
    (hx₁d : ∀ i, d i < x₁ i) (hx₂d : ∀ i, d i < x₂ i)
    (heq : GameTheory.nashProduct d x₁ = GameTheory.nashProduct d x₂) (hne : x₁ ≠ x₂) :
    let x : Fin 2 → ℝ := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
    x ∈ S ∧
      GameTheory.nashProduct d x =
        GameTheory.nashProduct d x₁ + (x₁ 0 - x₂ 0) * (x₂ 1 - x₁ 1) / 4 ∧
      GameTheory.nashProduct d x₁ < GameTheory.nashProduct d x := by
  intro x
  have hxS : x ∈ S := hconv hx₁S hx₂S (by norm_num) (by norm_num) (by norm_num)
  have hprod₁ : GameTheory.nashProduct d x₁ = (x₁ 0 - d 0) * (x₁ 1 - d 1) := by
    simp [GameTheory.nashProduct_def, Fin.prod_univ_two]
  have hprod₂ : GameTheory.nashProduct d x₂ = (x₂ 0 - d 0) * (x₂ 1 - d 1) := by
    simp [GameTheory.nashProduct_def, Fin.prod_univ_two]
  have hprodx : GameTheory.nashProduct d x =
      ((x₁ 0 + x₂ 0) / 2 - d 0) * ((x₁ 1 + x₂ 1) / 2 - d 1) := by
    simp [x, GameTheory.nashProduct_def, Fin.prod_univ_two]
    ring
  have hM : (x₁ 0 - d 0) * (x₁ 1 - d 1) = (x₂ 0 - d 0) * (x₂ 1 - d 1) := by
    rw [← hprod₁, ← hprod₂, heq]
  have hid : GameTheory.nashProduct d x =
      GameTheory.nashProduct d x₁ + (x₁ 0 - x₂ 0) * (x₂ 1 - x₁ 1) / 4 := by
    rw [hprodx, hprod₁]
    linarith [show ((x₁ 0 + x₂ 0) / 2 - d 0) * ((x₁ 1 + x₂ 1) / 2 - d 1) =
        ((x₁ 0 - d 0) * (x₁ 1 - d 1) + (x₂ 0 - d 0) * (x₂ 1 - d 1)) / 2 +
          (x₁ 0 - x₂ 0) * (x₂ 1 - x₁ 1) / 4 by ring]
  refine ⟨hxS, hid, ?_⟩
  rw [hid]
  have h0_ne : x₁ 0 ≠ x₂ 0 := by
    intro h0
    have h1_eq : x₁ 1 = x₂ 1 := by
      have hu0 : x₁ 0 - d 0 ≠ 0 := sub_ne_zero.mpr (hx₁d 0).ne'
      have hmul : (x₁ 0 - d 0) * (x₁ 1 - d 1) = (x₁ 0 - d 0) * (x₂ 1 - d 1) := by
        simpa only [h0] using hM
      exact sub_left_inj.mp (mul_left_cancel₀ hu0 hmul)
    apply hne
    ext i
    fin_cases i
    · exact h0
    · exact h1_eq
  have hcross : 0 < (x₁ 0 - x₂ 0) * (x₂ 1 - x₁ 1) := by
    rcases lt_or_gt_of_ne h0_ne with hlt | hgt
    · have hy_gt : x₂ 1 < x₁ 1 := by
        nlinarith [sub_pos.mpr (hx₁d 0), sub_pos.mpr (hx₁d 1),
          sub_pos.mpr (hx₂d 0), sub_pos.mpr (hx₂d 1)]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hy_gt)
    · have hy_lt : x₁ 1 < x₂ 1 := by
        nlinarith [sub_pos.mpr (hx₁d 0), sub_pos.mpr (hx₁d 1),
          sub_pos.mpr (hx₂d 0), sub_pos.mpr (hx₂d 1)]
      exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hy_lt)
  linarith

/-- **Existence and uniqueness of the planar Nash bargaining solution**: if $S \subseteq
\mathbb{R}^2$ (`Fin 2 → ℝ`) is compact and convex and there exists $x_0 \in S$ strictly
dominating the threat point $d$ ($d_0 < x_0(0)$ and $d_1 < x_0(1)$), then there exists a unique
point $\bar{x} \in S$ with $d \le \bar{x}$ maximizing $(u - d_0)(v - d_1)$, and moreover
$d_0 < \bar{x}(0)$ and $d_1 < \bar{x}(1)$. -/
theorem existsUnique_isNashBargainingSol_planar {S : Set (Fin 2 → ℝ)} (hcomp : IsCompact S)
    (hconv : Convex ℝ S) {d : Fin 2 → ℝ} (hstrict : ∃ x₀ ∈ S, d 0 < x₀ 0 ∧ d 1 < x₀ 1) :
    ∃! x : Fin 2 → ℝ, GameTheory.IsNashBargainingSol S d x ∧ d 0 < x 0 ∧ d 1 < x 1 := by
  have hstrict' : ∃ x₀ ∈ S, ∀ i, d i < x₀ i := by
    obtain ⟨x₀, hx₀S, h0, h1⟩ := hstrict
    refine ⟨x₀, hx₀S, fun i ↦ ?_⟩
    fin_cases i
    · exact h0
    · exact h1
  obtain ⟨x, hx, huniq⟩ := GameTheory.existsUnique_isNashBargainingSol hcomp hconv hstrict'
  refine ⟨x, ⟨hx, hx.disagreement_lt hstrict' 0, hx.disagreement_lt hstrict' 1⟩, ?_⟩
  intro y hy
  exact huniq y hy.1

end PlanarNashBargaining

end Papers.arxiv_2101_01079

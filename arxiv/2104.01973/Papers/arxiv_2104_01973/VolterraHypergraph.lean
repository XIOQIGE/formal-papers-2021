module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Duccio Fanelli,
   "Dynamical systems on hypergraphs", arXiv:2104.01973 (v1), https://arxiv.org/abs/2104.01973.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01973.CoupledDynamics
public import Papers.arxiv_2104_01973.SpectralLaplacian
public import Papers.arxiv_2104_01973.Errata
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Pattern Formation in the Higher-Order Generalized Volterra Model

This module formalizes the ecological predator–prey application from Section 2.3 of
Timoteo Carletti and Duccio Fanelli, *Dynamical systems on hypergraphs* (`arXiv:2104.01973v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_01973.volterraUncoupledRHS`: uncoupled Volterra predator–prey vector
  field (`\eqref{eq:Voltnospace}`).
- `Papers.arxiv_2104_01973.volterraCoexistEq`,
  `Papers.arxiv_2104_01973.volterraUncoupledRHS_coexistEq`,
  `Papers.arxiv_2104_01973.volterraCoexistEq_pos`,
  `Papers.arxiv_2104_01973.volterraCoexistEq_benchmark`: coexistence equilibrium $(x^*, y^*)$
  and its benchmark values $(3/52, 1/4)$.
- `Papers.arxiv_2104_01973.volterraPredatorFreeEq`,
  `Papers.arxiv_2104_01973.volterraUncoupledRHS_predatorFreeEq`: predator-free equilibrium
  $(0, r/s)$.
- `Papers.arxiv_2104_01973.volterraCouplingF`,
  `Papers.arxiv_2104_01973.volterraHypergraphRHS_eq_weightedAdj`,
  `Papers.arxiv_2104_01973.volterraHypergraphRHS_eq_consensusLap`: higher-order coupled Volterra
  system in both the $\mathbf{D}$-matrix form (`\eqref{eq:VoltnospaceHG}`) and consensus-Laplacian
  form (`\eqref{eq:VoltnospaceHG2}`).
- `Papers.arxiv_2104_01973.hasFDerivAt_volterraCouplingF_fst`,
  `Papers.arxiv_2104_01973.hasFDerivAt_volterraCouplingF_snd`,
  `Papers.arxiv_2104_01973.volterraJacobian_coexistEq_mode`: partial Fréchet Jacobians
  $\mathbf{J}_1, \mathbf{J}_2$ and eigenmode matrix $\mathbf{J}^{(\alpha)}$
  (`\eqref{eq:VoltnospaceHG2lin}`).
- `Papers.arxiv_2104_01973.volterraModeMatrix_det`,
  `Papers.arxiv_2104_01973.twoByTwoUnstable_iff`,
  `Papers.arxiv_2104_01973.volterraModeMatrix_zero_stable`: determinant formula, Routh–Hurwitz
  $2 \times 2$ instability criterion (`\eqref{eq:instab}`), and uncoupled stability at
  $\Lambda = 0$.
- `Papers.arxiv_2104_01973.volterraPredatorFreeModeMatrix`,
  `Papers.arxiv_2104_01973.volterraPredatorFreeModeMatrix_charpoly`: linearization at the
  predator-free equilibrium $(0, r/s)$.
- `Papers.arxiv_2104_01973.twoVertexEdgeHypergraph`,
  `Papers.arxiv_2104_01973.volterra_benchmark_pattern_formation`: concrete hypergraph
  joint-satisfiability and Turing-like pattern-formation instability witness at the paper's
  benchmark parameters.

## Source correspondence

- `CarlettiFanelli.tex:253-264` (``, `\eqref{eq:Voltnospace}`): uncoupled
  Volterra predator–prey model and coexistence equilibrium $(x^*, y^*)$.
- `CarlettiFanelli.tex:269-291` (`\eqref{eq:VoltnospaceHG}`, `\eqref{eq:VoltnospaceHG2}`):
  higher-order coupled Volterra model and homogeneous equilibrium invariance.
- `CarlettiFanelli.tex:291-323` (`\eqref{eq:VoltnospaceHG2lin}`, `\eqref{eq:instab}`):
  variational linearization, eigenmode Jacobian $\mathbf{J}^{(\alpha)}$, determinant, Routh–Hurwitz
  instability condition, and stability of the $\Lambda = 0$ mode.
- `CarlettiFanelli.tex:323-336` (``): benchmark ecological parameter set
  $c_1 = 2, c_2 = 13, r = 1, s = 1, d = 1/2, a = 1/2$ and power-law weight $\varphi(c) = c^{3/2}$.
- `CarlettiFanelli.tex:338-349` (``): predator-free homogeneous equilibrium
  $(0, r/s)$ and its linearized stability.
-/

public section

namespace Papers.arxiv_2104_01973

open Matrix BigOperators

section UncoupledVolterra

/-- Uncoupled generalized Volterra predator–prey vector field (`\eqref{eq:Voltnospace}`),
mapping $(x, y)$ to $(-d x + c_1 x y,\; r y - s y^2 - c_2 x y)$. -/
def volterraUncoupledRHS (c₁ c₂ r s d : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-d * z 0 + c₁ * z 0 * z 1, r * z 1 - s * z 1 ^ 2 - c₂ * z 0 * z 1]

lemma volterraUncoupledRHS_def (c₁ c₂ r s d : ℝ) :
    volterraUncoupledRHS c₁ c₂ r s d =
      fun z ↦ ![-d * z 0 + c₁ * z 0 * z 1, r * z 1 - s * z 1 ^ 2 - c₂ * z 0 * z 1] := by
  unfold volterraUncoupledRHS
  rfl

@[simp]
lemma volterraUncoupledRHS_apply_zero (c₁ c₂ r s d : ℝ) (z : Fin 2 → ℝ) :
    volterraUncoupledRHS c₁ c₂ r s d z 0 = -d * z 0 + c₁ * z 0 * z 1 := by
  unfold volterraUncoupledRHS
  rfl

@[simp]
lemma volterraUncoupledRHS_apply_one (c₁ c₂ r s d : ℝ) (z : Fin 2 → ℝ) :
    volterraUncoupledRHS c₁ c₂ r s d z 1 = r * z 1 - s * z 1 ^ 2 - c₂ * z 0 * z 1 := by
  unfold volterraUncoupledRHS
  rfl

/-- Coexistence equilibrium $(x^*, y^*) = \left(\frac{c_1 r - s d}{c_1 c_2}, \frac{d}{c_1}\right)$
of the uncoupled Volterra model (`CarlettiFanelli.tex:264`). -/
noncomputable def volterraCoexistEq (c₁ c₂ r s d : ℝ) : Fin 2 → ℝ :=
  ![(c₁ * r - s * d) / (c₁ * c₂), d / c₁]

lemma volterraCoexistEq_def (c₁ c₂ r s d : ℝ) :
    volterraCoexistEq c₁ c₂ r s d = ![(c₁ * r - s * d) / (c₁ * c₂), d / c₁] := by
  unfold volterraCoexistEq
  rfl

@[simp]
lemma volterraCoexistEq_apply_zero (c₁ c₂ r s d : ℝ) :
    volterraCoexistEq c₁ c₂ r s d 0 = (c₁ * r - s * d) / (c₁ * c₂) := by
  unfold volterraCoexistEq
  rfl

@[simp]
lemma volterraCoexistEq_apply_one (c₁ c₂ r s d : ℝ) :
    volterraCoexistEq c₁ c₂ r s d 1 = d / c₁ := by
  unfold volterraCoexistEq
  rfl

/-- The coexistence point $(x^*, y^*)$ is an equilibrium of `volterraUncoupledRHS` whenever
$c_1 \neq 0$ and $c_2 \neq 0$ (`CarlettiFanelli.tex:264`). -/
theorem volterraUncoupledRHS_coexistEq {c₁ c₂ r s d : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    volterraUncoupledRHS c₁ c₂ r s d (volterraCoexistEq c₁ c₂ r s d) = 0 := by
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, volterraUncoupledRHS_apply_zero, volterraCoexistEq_apply_zero,
      volterraCoexistEq_apply_one, Pi.zero_apply]
    field_simp [hc₁, hc₂]
    ring
  · simp only [Fin.mk_one, volterraUncoupledRHS_apply_one, volterraCoexistEq_apply_zero,
      volterraCoexistEq_apply_one, Pi.zero_apply]
    field_simp [hc₁, hc₂]
    ring

/-- Strict positivity of both components of $(x^*, y^*)$ when $c_1, c_2, d > 0$ and
$c_1 r - s d > 0$ (`CarlettiFanelli.tex:264`). -/
theorem volterraCoexistEq_pos {c₁ c₂ r s d : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd : 0 < d) (hpos : 0 < c₁ * r - s * d) :
    0 < volterraCoexistEq c₁ c₂ r s d 0 ∧ 0 < volterraCoexistEq c₁ c₂ r s d 1 := by
  simp only [volterraCoexistEq_apply_zero, volterraCoexistEq_apply_one]
  exact ⟨div_pos hpos (mul_pos hc₁ hc₂), div_pos hd hc₁⟩

/-- Benchmark coexistence equilibrium $(x^*, y^*) = (3/52, 1/4)$ at $c_1 = 2, c_2 = 13, r = 1,
s = 1, d = 1/2$ (`CarlettiFanelli.tex:264`). -/
theorem volterraCoexistEq_benchmark :
    volterraCoexistEq 2 13 1 1 (1 / 2) 0 = 3 / 52 ∧
      volterraCoexistEq 2 13 1 1 (1 / 2) 1 = 1 / 4 := by
  simp only [volterraCoexistEq_apply_zero, volterraCoexistEq_apply_one]
  norm_num

/-- Predator-free equilibrium $(\tilde{x}, \tilde{y}) = (0, r/s)$ of the uncoupled Volterra
model (`CarlettiFanelli.tex:338`). -/
noncomputable def volterraPredatorFreeEq (r s : ℝ) : Fin 2 → ℝ :=
  ![0, r / s]

lemma volterraPredatorFreeEq_def (r s : ℝ) :
    volterraPredatorFreeEq r s = ![0, r / s] := by
  unfold volterraPredatorFreeEq
  rfl

@[simp]
lemma volterraPredatorFreeEq_apply_zero (r s : ℝ) :
    volterraPredatorFreeEq r s 0 = 0 := by
  unfold volterraPredatorFreeEq
  rfl

@[simp]
lemma volterraPredatorFreeEq_apply_one (r s : ℝ) :
    volterraPredatorFreeEq r s 1 = r / s := by
  unfold volterraPredatorFreeEq
  rfl

/-- The predator-free state $(0, r/s)$ is an equilibrium of `volterraUncoupledRHS` whenever
$s \neq 0$ (`CarlettiFanelli.tex:338`). -/
theorem volterraUncoupledRHS_predatorFreeEq {c₁ c₂ r s d : ℝ} (hs : s ≠ 0) :
    volterraUncoupledRHS c₁ c₂ r s d (volterraPredatorFreeEq r s) = 0 := by
  ext k
  fin_cases k
  · simp
  · simp only [Fin.mk_one, volterraUncoupledRHS_apply_one, volterraPredatorFreeEq_apply_zero,
      volterraPredatorFreeEq_apply_one, Pi.zero_apply]
    field_simp [hs]
    ring

end UncoupledVolterra

section CoupledVolterra

/-- Bivariate higher-order interaction map $\mathbf{F}(\mathbf{z}_1, \mathbf{z}_2)$ for the
coupled Volterra model (`\eqref{eq:VoltnospaceHG}`), where $\mathbf{z}_1 = (x_i, y_i)$ is the
local state and $\mathbf{z}_2 = (x_j, y_j)$ is the neighbor state. -/
def volterraCouplingF (c₁ c₂ r s d a : ℝ) (z₁ z₂ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-d * z₁ 0 + a * c₁ * z₁ 1 * z₂ 0 + (1 - a) * c₁ * z₁ 0 * z₂ 1,
    r * z₁ 1 - s * z₁ 1 * z₂ 1 - c₂ * z₁ 1 * z₂ 0]

lemma volterraCouplingF_def (c₁ c₂ r s d a : ℝ) :
    volterraCouplingF c₁ c₂ r s d a =
      fun z₁ z₂ ↦
        ![-d * z₁ 0 + a * c₁ * z₁ 1 * z₂ 0 + (1 - a) * c₁ * z₁ 0 * z₂ 1,
          r * z₁ 1 - s * z₁ 1 * z₂ 1 - c₂ * z₁ 1 * z₂ 0] := by
  unfold volterraCouplingF
  rfl

@[simp]
lemma volterraCouplingF_apply_zero (c₁ c₂ r s d a : ℝ) (z₁ z₂ : Fin 2 → ℝ) :
    volterraCouplingF c₁ c₂ r s d a z₁ z₂ 0 =
      -d * z₁ 0 + a * c₁ * z₁ 1 * z₂ 0 + (1 - a) * c₁ * z₁ 0 * z₂ 1 := by
  unfold volterraCouplingF
  rfl

@[simp]
lemma volterraCouplingF_apply_one (c₁ c₂ r s d a : ℝ) (z₁ z₂ : Fin 2 → ℝ) :
    volterraCouplingF c₁ c₂ r s d a z₁ z₂ 1 =
      r * z₁ 1 - s * z₁ 1 * z₂ 1 - c₂ * z₁ 1 * z₂ 0 := by
  unfold volterraCouplingF
  rfl

/-- Diagonal consistency $\mathbf{F}(\mathbf{z}, \mathbf{z}) = \mathbf{f}(\mathbf{z})$
between the higher-order Volterra coupling kernel and the uncoupled Volterra vector field. -/
theorem volterraCouplingF_diag (c₁ c₂ r s d a : ℝ) (z : Fin 2 → ℝ) :
    volterraCouplingF c₁ c₂ r s d a z z = volterraUncoupledRHS c₁ c₂ r s d z := by
  ext k
  fin_cases k <;> simp <;> ring

/-- Equivalence between `highOrderCoupledRHS H φ (volterraCouplingF c₁ c₂ r s d a)` and the
weighted-adjacency coupled Volterra system `\eqref{eq:VoltnospaceHG}` whenever $d_i \neq 0$. -/
theorem volterraHypergraphRHS_eq_weightedAdj {V : Type*} (H : Hypergraph V)
    [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, nodeWeightedDegree H φ i ≠ 0)
    (c₁ c₂ r s d a : ℝ) (z : H.vertexSet → Fin 2 → ℝ) (i : H.vertexSet) :
    highOrderCoupledRHS H φ (volterraCouplingF c₁ c₂ r s d a) z i 0 =
      -d * z i 0 +
        a * c₁ * z i 1 *
          ((nodeWeightedDegree H φ i)⁻¹ * ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * z j 0) +
        (1 - a) * c₁ * z i 0 *
          ((nodeWeightedDegree H φ i)⁻¹ *
            ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * z j 1) ∧
    highOrderCoupledRHS H φ (volterraCouplingF c₁ c₂ r s d a) z i 1 =
      r * z i 1 -
        s * z i 1 *
          ((nodeWeightedDegree H φ i)⁻¹ * ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * z j 1) -
        c₂ * z i 1 *
          ((nodeWeightedDegree H φ i)⁻¹ *
            ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * z j 0) := by
  have hsum_d :
      (nodeWeightedDegree H φ i)⁻¹ * ∑ j : H.vertexSet, weightedAdjMatrix H φ i j = 1 := by
    rw [← nodeWeightedDegree_def, inv_mul_cancel₀ (hd i)]
  refine ⟨?_, ?_⟩
  · simp only [highOrderCoupledRHS_apply, Pi.smul_apply, Finset.sum_apply,
      volterraCouplingF_apply_zero, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h0 :
        (∑ j : H.vertexSet, weightedAdjMatrix H φ i j * (-d * z i 0)) =
          (-d * z i 0) * ∑ j : H.vertexSet, weightedAdjMatrix H φ i j := by
      rw [← Finset.sum_mul]
      ring
    have h1 :
        (∑ j : H.vertexSet, weightedAdjMatrix H φ i j * (a * c₁ * z i 1 * z j 0)) =
          a * c₁ * z i 1 * ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * z j 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 :
        (∑ j : H.vertexSet, weightedAdjMatrix H φ i j * ((1 - a) * c₁ * z i 0 * z j 1)) =
          (1 - a) * c₁ * z i 0 * ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * z j 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h0, h1, h2]
    calc
      (nodeWeightedDegree H φ i)⁻¹ * (-d * z i 0 * ∑ j, weightedAdjMatrix H φ i j) +
            (nodeWeightedDegree H φ i)⁻¹ *
              (a * c₁ * z i 1 * ∑ j, weightedAdjMatrix H φ i j * z j 0) +
          (nodeWeightedDegree H φ i)⁻¹ *
            ((1 - a) * c₁ * z i 0 * ∑ j, weightedAdjMatrix H φ i j * z j 1)
        = -d * z i 0 * ((nodeWeightedDegree H φ i)⁻¹ * ∑ j, weightedAdjMatrix H φ i j) +
            a * c₁ * z i 1 *
              ((nodeWeightedDegree H φ i)⁻¹ * ∑ j, weightedAdjMatrix H φ i j * z j 0) +
            (1 - a) * c₁ * z i 0 *
              ((nodeWeightedDegree H φ i)⁻¹ * ∑ j, weightedAdjMatrix H φ i j * z j 1) := by ring
      _ = -d * z i 0 +
            a * c₁ * z i 1 *
              ((nodeWeightedDegree H φ i)⁻¹ * ∑ j, weightedAdjMatrix H φ i j * z j 0) +
            (1 - a) * c₁ * z i 0 *
              ((nodeWeightedDegree H φ i)⁻¹ * ∑ j, weightedAdjMatrix H φ i j * z j 1) := by
          rw [hsum_d]
          ring
  · simp only [highOrderCoupledRHS_apply, Pi.smul_apply, Finset.sum_apply,
      volterraCouplingF_apply_one, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have h0 :
        (∑ j : H.vertexSet, weightedAdjMatrix H φ i j * (r * z i 1)) =
          (r * z i 1) * ∑ j : H.vertexSet, weightedAdjMatrix H φ i j := by
      rw [← Finset.sum_mul]
      ring
    have h1 :
        (∑ j : H.vertexSet, weightedAdjMatrix H φ i j * (s * z i 1 * z j 1)) =
          s * z i 1 * ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * z j 1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 :
        (∑ j : H.vertexSet, weightedAdjMatrix H φ i j * (c₂ * z i 1 * z j 0)) =
          c₂ * z i 1 * ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * z j 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h0, h1, h2]
    calc
      (nodeWeightedDegree H φ i)⁻¹ * (r * z i 1 * ∑ j, weightedAdjMatrix H φ i j) -
            (nodeWeightedDegree H φ i)⁻¹ *
              (s * z i 1 * ∑ j, weightedAdjMatrix H φ i j * z j 1) -
          (nodeWeightedDegree H φ i)⁻¹ *
            (c₂ * z i 1 * ∑ j, weightedAdjMatrix H φ i j * z j 0)
        = r * z i 1 * ((nodeWeightedDegree H φ i)⁻¹ * ∑ j, weightedAdjMatrix H φ i j) -
            s * z i 1 *
              ((nodeWeightedDegree H φ i)⁻¹ * ∑ j, weightedAdjMatrix H φ i j * z j 1) -
            c₂ * z i 1 *
              ((nodeWeightedDegree H φ i)⁻¹ * ∑ j, weightedAdjMatrix H φ i j * z j 0) := by ring
      _ = r * z i 1 -
            s * z i 1 *
              ((nodeWeightedDegree H φ i)⁻¹ * ∑ j, weightedAdjMatrix H φ i j * z j 1) -
            c₂ * z i 1 *
              ((nodeWeightedDegree H φ i)⁻¹ * ∑ j, weightedAdjMatrix H φ i j * z j 0) := by
          rw [hsum_d]
          ring

/-- Equivalence between `highOrderCoupledRHS H φ (volterraCouplingF c₁ c₂ r s d a)` and the
consensus-Laplacian coupled Volterra system `\eqref{eq:VoltnospaceHG2}` whenever $d_i \neq 0$. -/
theorem volterraHypergraphRHS_eq_consensusLap {V : Type*} (H : Hypergraph V)
    [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, nodeWeightedDegree H φ i ≠ 0)
    (c₁ c₂ r s d a : ℝ) (z : H.vertexSet → Fin 2 → ℝ) (i : H.vertexSet) :
    highOrderCoupledRHS H φ (volterraCouplingF c₁ c₂ r s d a) z i 0 =
      -d * z i 0 + c₁ * z i 1 * z i 0 +
        a * c₁ * z i 1 * ∑ j : H.vertexSet, consensusHyperLaplacian H φ i j * z j 0 +
        (1 - a) * c₁ * z i 0 * ∑ j : H.vertexSet, consensusHyperLaplacian H φ i j * z j 1 ∧
    highOrderCoupledRHS H φ (volterraCouplingF c₁ c₂ r s d a) z i 1 =
      r * z i 1 - s * z i 1 ^ 2 - c₂ * z i 1 * z i 0 -
        s * z i 1 * ∑ j : H.vertexSet, consensusHyperLaplacian H φ i j * z j 1 -
        c₂ * z i 1 * ∑ j : H.vertexSet, consensusHyperLaplacian H φ i j * z j 0 := by
  classical
  have hlap : ∀ w : H.vertexSet → ℝ,
      (nodeWeightedDegree H φ i)⁻¹ * ∑ j : H.vertexSet, weightedAdjMatrix H φ i j * w j =
        w i + ∑ j : H.vertexSet, consensusHyperLaplacian H φ i j * w j := by
    intro w
    simp only [consensusHyperLaplacian_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, div_eq_inv_mul, mul_assoc,
      ← Finset.mul_sum]
    ring
  obtain ⟨h0, h1⟩ := volterraHypergraphRHS_eq_weightedAdj H φ hd c₁ c₂ r s d a z i
  refine ⟨?_, ?_⟩
  · rw [h0, hlap (fun j ↦ z j 0), hlap (fun j ↦ z j 1)]
    ring
  · rw [h1, hlap (fun j ↦ z j 1), hlap (fun j ↦ z j 0)]
    ring

/-- Spatially homogeneous coexistence equilibrium invariance (`CarlettiFanelli.tex:291`):
$\mathbf{x}^{(i)} = (x^*, y^*)$ is an equilibrium of the higher-order coupled Volterra system. -/
theorem highOrderCoupledRHS_volterra_coexistEq {V : Type*} (H : Hypergraph V)
    [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, nodeWeightedDegree H φ i ≠ 0)
    {c₁ c₂ r s d a : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    highOrderCoupledRHS H φ (volterraCouplingF c₁ c₂ r s d a)
      (fun _ ↦ volterraCoexistEq c₁ c₂ r s d) = 0 := by
  ext i k
  rw [highOrderCoupledRHS_const H φ (volterraUncoupledRHS c₁ c₂ r s d)
    (volterraCouplingF c₁ c₂ r s d a) (volterraCouplingF_diag c₁ c₂ r s d a) hd,
    volterraUncoupledRHS_coexistEq hc₁ hc₂]
  rfl

/-- Spatially homogeneous predator-free equilibrium invariance (`CarlettiFanelli.tex:338`):
$\mathbf{x}^{(i)} = (0, r/s)$ is an equilibrium of the higher-order coupled Volterra system. -/
theorem highOrderCoupledRHS_volterra_predatorFreeEq {V : Type*} (H : Hypergraph V)
    [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, nodeWeightedDegree H φ i ≠ 0)
    {c₁ c₂ r s d a : ℝ} (hs : s ≠ 0) :
    highOrderCoupledRHS H φ (volterraCouplingF c₁ c₂ r s d a)
      (fun _ ↦ volterraPredatorFreeEq r s) = 0 := by
  ext i k
  rw [highOrderCoupledRHS_const H φ (volterraUncoupledRHS c₁ c₂ r s d)
    (volterraCouplingF c₁ c₂ r s d a) (volterraCouplingF_diag c₁ c₂ r s d a) hd,
    volterraUncoupledRHS_predatorFreeEq hs]
  rfl

end CoupledVolterra

section VolterraLinearization

/-- First partial Jacobian matrix $\mathbf{J}_1 = \partial_{\mathbf{z}_1}\mathbf{F}(\mathbf{z}_0,
\mathbf{z}_0)$ of `volterraCouplingF` at $\mathbf{z}_0 = (x^*, y^*)$. -/
def volterraJacobianFst (c₁ c₂ r s d a xStar yStar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-d + (1 - a) * c₁ * yStar, a * c₁ * xStar; 0, r - s * yStar - c₂ * xStar]

lemma volterraJacobianFst_def (c₁ c₂ r s d a xStar yStar : ℝ) :
    volterraJacobianFst c₁ c₂ r s d a xStar yStar =
      !![-d + (1 - a) * c₁ * yStar, a * c₁ * xStar; 0, r - s * yStar - c₂ * xStar] := by
  unfold volterraJacobianFst
  rfl

@[simp]
lemma volterraJacobianFst_apply (c₁ c₂ r s d a xStar yStar : ℝ) (i j : Fin 2) :
    volterraJacobianFst c₁ c₂ r s d a xStar yStar i j =
      !![-d + (1 - a) * c₁ * yStar, a * c₁ * xStar; 0, r - s * yStar - c₂ * xStar] i j := by
  unfold volterraJacobianFst
  rfl

/-- Second partial Jacobian matrix $\mathbf{J}_2 = \partial_{\mathbf{z}_2}\mathbf{F}(\mathbf{z}_0,
\mathbf{z}_0)$ of `volterraCouplingF` at $\mathbf{z}_0 = (x^*, y^*)$
(`\eqref{eq:VoltnospaceHG2lin}`). -/
def volterraJacobianSnd (c₁ c₂ s a xStar yStar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a * c₁ * yStar, (1 - a) * c₁ * xStar; -c₂ * yStar, -s * yStar]

lemma volterraJacobianSnd_def (c₁ c₂ s a xStar yStar : ℝ) :
    volterraJacobianSnd c₁ c₂ s a xStar yStar =
      !![a * c₁ * yStar, (1 - a) * c₁ * xStar; -c₂ * yStar, -s * yStar] := by
  unfold volterraJacobianSnd
  rfl

@[simp]
lemma volterraJacobianSnd_apply (c₁ c₂ s a xStar yStar : ℝ) (i j : Fin 2) :
    volterraJacobianSnd c₁ c₂ s a xStar yStar i j =
      !![a * c₁ * yStar, (1 - a) * c₁ * xStar; -c₂ * yStar, -s * yStar] i j := by
  unfold volterraJacobianSnd
  rfl

/-- Joint Fréchet derivative of `Function.uncurry (volterraCouplingF c₁ c₂ r s d a)` at
$(![x^*, y^*], ![x^*, y^*])$. -/
theorem hasFDerivAt_volterraCouplingF_uncurry (c₁ c₂ r s d a xStar yStar : ℝ) :
    HasFDerivAt (Function.uncurry (volterraCouplingF c₁ c₂ r s d a))
      ((volterraJacobianFst c₁ c₂ r s d a xStar yStar).mulVecLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) +
        (volterraJacobianSnd c₁ c₂ s a xStar yStar).mulVecLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
      (![xStar, yStar], ![xStar, yStar]) := by
  let x₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let y₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let x₂ : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let y₂ : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let p₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![xStar, yStar], ![xStar, yStar])
  have hx₁ : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0) x₁ p₀ := x₁.hasFDerivAt
  have hy₁ : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 1) y₁ p₀ := y₁.hasFDerivAt
  have hx₂ : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 0) x₂ p₀ := x₂.hasFDerivAt
  have hy₂ : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1) y₂ p₀ := y₂.hasFDerivAt
  rw [hasFDerivAt_pi']
  intro k
  fin_cases k
  · dsimp only
    simp only [Fin.zero_eta]
    change HasFDerivAt (fun x ↦ volterraCouplingF c₁ c₂ r s d a x.1 x.2 0) _ p₀
    simp only [volterraCouplingF_apply_zero]
    have heq0 :
        (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          -d * x.1 0 + a * c₁ * x.1 1 * x.2 0 + (1 - a) * c₁ * x.1 0 * x.2 1) =
          fun i ↦ -d * i.1 0 + a * c₁ * (i.1 1 * i.2 0) + (1 - a) * c₁ * (i.1 0 * i.2 1) := by
      ext x; ring
    rw [heq0]
    have h0 :=
      ((hx₁.const_mul (-d)).fun_add ((hy₁.fun_mul hx₂).const_mul (a * c₁))).fun_add
        ((hx₁.fun_mul hy₂).const_mul ((1 - a) * c₁))
    refine h0.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [x₁, y₁, x₂, y₂, p₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · dsimp only
    simp only [Fin.mk_one]
    change HasFDerivAt (fun x ↦ volterraCouplingF c₁ c₂ r s d a x.1 x.2 1) _ p₀
    simp only [volterraCouplingF_apply_one, mul_assoc]
    have h1 :=
      ((hy₁.const_mul r).fun_sub ((hy₁.fun_mul hy₂).const_mul s)).fun_sub
        ((hy₁.fun_mul hx₂).const_mul c₂)
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [y₁, x₂, y₂, p₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- First partial Fréchet derivative $\partial_{\mathbf{z}_1}\mathbf{F}(\mathbf{z}_0,
\mathbf{z}_0) = \mathbf{J}_1$ of `volterraCouplingF` at $\mathbf{z}_0 = (x^*, y^*)$. -/
theorem hasFDerivAt_volterraCouplingF_fst (c₁ c₂ r s d a xStar yStar : ℝ) :
    HasFDerivAt (fun z ↦ volterraCouplingF c₁ c₂ r s d a z ![xStar, yStar])
      (volterraJacobianFst c₁ c₂ r s d a xStar yStar).mulVecLin.toContinuousLinearMap
      ![xStar, yStar] := by
  have hid : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z)
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) ![xStar, yStar] := hasFDerivAt_id _
  have hconst : HasFDerivAt (fun _ : Fin 2 → ℝ ↦ ![xStar, yStar])
      (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ![xStar, yStar] := hasFDerivAt_const _ _
  have hcomp :=
    HasFDerivAt.comp (f := fun z : Fin 2 → ℝ ↦ (z, ![xStar, yStar])) ![xStar, yStar]
      (hasFDerivAt_volterraCouplingF_uncurry c₁ c₂ r s d a xStar yStar) (hid.prodMk hconst)
  refine hcomp.congr_fderiv ?_
  ext u k
  fin_cases k <;> simp

/-- Second partial Fréchet derivative $\partial_{\mathbf{z}_2}\mathbf{F}(\mathbf{z}_0,
\mathbf{z}_0) = \mathbf{J}_2$ of `volterraCouplingF` at $\mathbf{z}_0 = (x^*, y^*)$. -/
theorem hasFDerivAt_volterraCouplingF_snd (c₁ c₂ r s d a xStar yStar : ℝ) :
    HasFDerivAt (fun z ↦ volterraCouplingF c₁ c₂ r s d a ![xStar, yStar] z)
      (volterraJacobianSnd c₁ c₂ s a xStar yStar).mulVecLin.toContinuousLinearMap
      ![xStar, yStar] := by
  have hid : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z)
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) ![xStar, yStar] := hasFDerivAt_id _
  have hconst : HasFDerivAt (fun _ : Fin 2 → ℝ ↦ ![xStar, yStar])
      (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ![xStar, yStar] := hasFDerivAt_const _ _
  have hcomp :=
    HasFDerivAt.comp (f := fun z : Fin 2 → ℝ ↦ (![xStar, yStar], z)) ![xStar, yStar]
      (hasFDerivAt_volterraCouplingF_uncurry c₁ c₂ r s d a xStar yStar) (hconst.prodMk hid)
  refine hcomp.congr_fderiv ?_
  ext u k
  fin_cases k <;> simp

/-- Fréchet linearization of the higher-order coupled Volterra vector field around any
homogeneous state $\mathbf{x}^{(i)} = (x^*, y^*)$. -/
theorem hasFDerivAt_highOrderCoupledRHS_volterra {V : Type*} (H : Hypergraph V)
    [Fintype H.vertexSet] [Fintype H.edgeSet] (φ : ℕ → ℝ)
    (hd : ∀ i : H.vertexSet, nodeWeightedDegree H φ i ≠ 0)
    (c₁ c₂ r s d a xStar yStar : ℝ) :
    HasFDerivAt (highOrderCoupledRHS H φ (volterraCouplingF c₁ c₂ r s d a))
      (highOrderLinearizedRHS H φ
        (volterraJacobianFst c₁ c₂ r s d a xStar yStar)
        (volterraJacobianSnd c₁ c₂ s a xStar yStar))
      (fun _ ↦ ![xStar, yStar]) :=
  hasFDerivAt_highOrderCoupledRHS H φ
    (hasFDerivAt_volterraCouplingF_uncurry c₁ c₂ r s d a xStar yStar)
    (hasFDerivAt_volterraCouplingF_fst c₁ c₂ r s d a xStar yStar)
    (hasFDerivAt_volterraCouplingF_snd c₁ c₂ r s d a xStar yStar) hd

/-- At the coexistence equilibrium $(x^*, y^*) = \left(\frac{c_1 r - s d}{c_1 c_2},
\frac{d}{c_1}\right)$, the sum $\mathbf{J} = \mathbf{J}_1 + \mathbf{J}_2$ simplifies to
$\begin{pmatrix} 0 & c_1 x^* \\ -c_2 y^* & -s y^* \end{pmatrix}$
(`\eqref{eq:VoltnospaceHG2lin}`). -/
theorem volterraJacobian_coexistEq_sum {c₁ c₂ r s d a : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    let xStar := volterraCoexistEq c₁ c₂ r s d 0
    let yStar := volterraCoexistEq c₁ c₂ r s d 1
    volterraJacobianFst c₁ c₂ r s d a xStar yStar + volterraJacobianSnd c₁ c₂ s a xStar yStar =
      !![(0 : ℝ), c₁ * xStar; -c₂ * yStar, -s * yStar] := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · field_simp [hc₁]
    ring
  · ring
  · field_simp [hc₁, hc₂]
    ring

/-- At the coexistence equilibrium $(x^*, y^*)$, the linearized eigenmode operator
$\mathbf{J}_1 + \mathbf{J}_2 + \Lambda \mathbf{J}_2$ equals `volterraModeMatrix`
(`\eqref{eq:VoltnospaceHG2lin}`). -/
theorem volterraJacobian_coexistEq_mode {c₁ c₂ r s d a : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (Λ : ℝ) :
    let xStar := volterraCoexistEq c₁ c₂ r s d 0
    let yStar := volterraCoexistEq c₁ c₂ r s d 1
    volterraJacobianFst c₁ c₂ r s d a xStar yStar +
      volterraJacobianSnd c₁ c₂ s a xStar yStar +
      Λ • volterraJacobianSnd c₁ c₂ s a xStar yStar =
        volterraModeMatrix c₁ c₂ s a xStar yStar Λ := by
  dsimp only
  rw [volterraJacobian_coexistEq_sum (a := a) hc₁ hc₂]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [volterraJacobianSnd_apply, volterraModeMatrix_apply]

/-- Determinant formula for the linearized Volterra eigenmode matrix $\mathbf{J}^{(\alpha)}$
(`CarlettiFanelli.tex:319`):
$\det \mathbf{J}^{(\alpha)} = c_1 y^* (1 + \Lambda)\left[\Lambda(c_2 x^*(1 - a) - a s y^*) +
c_2 x^*\right]$. -/
theorem volterraModeMatrix_det (c₁ c₂ s a xStar yStar Λ : ℝ) :
    (volterraModeMatrix c₁ c₂ s a xStar yStar Λ).det =
      c₁ * yStar * (1 + Λ) *
        (Λ * (c₂ * xStar * (1 - a) - a * s * yStar) + c₂ * xStar) := by
  simp [Matrix.det_fin_two, volterraModeMatrix_apply]
  ring

/-- Linear instability predicate for a real $2 \times 2$ matrix with trace `trM` and determinant
`detM`: there exists a complex root $\lambda$ of $\lambda^2 - \mathrm{tr}\,\lambda + \det = 0$
with $\mathrm{Re}(\lambda) > 0$ (`CarlettiFanelli.tex:307-315`). -/
def twoByTwoUnstable (trM detM : ℝ) : Prop :=
  ∃ lam : ℂ, lam ^ 2 - (trM : ℂ) * lam + (detM : ℂ) = 0 ∧ 0 < lam.re

lemma twoByTwoUnstable_def (trM detM : ℝ) :
    twoByTwoUnstable trM detM ↔
      ∃ lam : ℂ, lam ^ 2 - (trM : ℂ) * lam + (detM : ℂ) = 0 ∧ 0 < lam.re :=
  Iff.rfl

/-- Exact Routh–Hurwitz $2 \times 2$ instability characterization: a real $2 \times 2$
characteristic polynomial $\lambda^2 - \mathrm{tr}\,\lambda + \det = 0$ has a root with strictly
positive real part if and only if $\mathrm{tr} > 0$ or $\det < 0$ (`\eqref{eq:instab}`). -/
theorem twoByTwoUnstable_iff (trM detM : ℝ) :
    twoByTwoUnstable trM detM ↔ 0 < trM ∨ detM < 0 := by
  constructor
  · rintro ⟨lam, hroot, hre⟩
    have hre_eq : lam.re ^ 2 - lam.im ^ 2 - trM * lam.re + detM = 0 := by
      have h := congrArg Complex.re hroot
      simp only [sq, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at h
      linarith
    have him_eq : lam.im * (2 * lam.re - trM) = 0 := by
      have h := congrArg Complex.im hroot
      simp only [sq, Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at h
      linarith
    rcases mul_eq_zero.mp him_eq with him0 | htr
    · by_cases hpos : 0 < trM
      · exact Or.inl hpos
      · right
        push Not at hpos
        rw [him0] at hre_eq
        nlinarith
    · left
      linarith
  · rintro (htr | hdet)
    · set Δ : ℝ := trM ^ 2 - 4 * detM
      by_cases hΔ : 0 ≤ Δ
      · set s : ℝ := Real.sqrt Δ
        have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ
        have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg Δ
        refine ⟨(((trM + s) / 2 : ℝ) : ℂ), ?_, ?_⟩
        · norm_cast
          have hpoly : ((trM + s) / 2) ^ 2 - trM * ((trM + s) / 2) + detM = 0 := by
            have : s ^ 2 = trM ^ 2 - 4 * detM := hs_sq
            linarith [show ((trM + s) / 2) ^ 2 - trM * ((trM + s) / 2) + detM =
              (s ^ 2 - (trM ^ 2 - 4 * detM)) / 4 by ring]
          exact hpoly
        · simp only [Complex.ofReal_re]
          linarith
      · push Not at hΔ
        set s : ℝ := Real.sqrt (-Δ)
        have hs_sq : s ^ 2 = -Δ := Real.sq_sqrt (by linarith)
        refine ⟨⟨trM / 2, s / 2⟩, ?_, ?_⟩
        · apply Complex.ext
          · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
            have : s ^ 2 = -(trM ^ 2 - 4 * detM) := hs_sq
            linarith [show trM / 2 * (trM / 2) - s / 2 * (s / 2) - trM * (trM / 2) + detM =
              (-(s ^ 2 + (trM ^ 2 - 4 * detM))) / 4 by ring]
          · simp only [sq, Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]
            ring
        · simp only
          linarith
    · set Δ : ℝ := trM ^ 2 - 4 * detM
      have hΔ_pos : 0 < Δ := by
        dsimp [Δ]
        nlinarith [sq_nonneg trM]
      set s : ℝ := Real.sqrt Δ
      have hs_sq : s ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
      have htr_lt_s : -trM < s := by
        have hsq_lt : (-trM) ^ 2 < s ^ 2 := by
          rw [hs_sq]
          dsimp [Δ]
          linarith
        nlinarith
      refine ⟨(((trM + s) / 2 : ℝ) : ℂ), ?_, ?_⟩
      · norm_cast
        have : s ^ 2 = trM ^ 2 - 4 * detM := hs_sq
        linarith [show ((trM + s) / 2) ^ 2 - trM * ((trM + s) / 2) + detM =
          (s ^ 2 - (trM ^ 2 - 4 * detM)) / 4 by ring]
      · simp only [Complex.ofReal_re]
        linarith

/-- Instability condition `\eqref{eq:instab}` (`CarlettiFanelli.tex:315`): if
$\mathrm{tr}\,\mathbf{J} > 0$, or $\mathrm{tr}\,\mathbf{J} < 0$ and $\det\mathbf{J} < 0$,
then `twoByTwoUnstable` holds. -/
theorem twoByTwoUnstable_of_paper_instab {trM detM : ℝ}
    (h : 0 < trM ∨ (trM < 0 ∧ detM < 0)) : twoByTwoUnstable trM detM :=
  (twoByTwoUnstable_iff trM detM).mpr (h.imp id fun h2 ↦ h2.2)

/-- At the uncoupled mode $\Lambda = 0$, the trace of $\mathbf{J}^{(1)}$ at the coexistence
equilibrium $(x^*, y^*)$ is strictly negative (`CarlettiFanelli.tex:321-322`). -/
theorem volterraModeMatrix_zero_trace_neg {c₁ c₂ r s d a : ℝ}
    (hc₁ : 0 < c₁) (hs : 0 < s) (hd : 0 < d) :
    let xStar := volterraCoexistEq c₁ c₂ r s d 0
    let yStar := volterraCoexistEq c₁ c₂ r s d 1
    Matrix.trace (volterraModeMatrix c₁ c₂ s a xStar yStar 0) < 0 := by
  dsimp only
  rw [volterraModeMatrix_trace_repair]
  simp only [volterraCoexistEq_apply_one, zero_mul, add_zero]
  have hy : 0 < d / c₁ := div_pos hd hc₁
  nlinarith

/-- At the uncoupled mode $\Lambda = 0$, the determinant of $\mathbf{J}^{(1)}$ at the coexistence
equilibrium $(x^*, y^*)$ is strictly positive (`CarlettiFanelli.tex:322`). -/
theorem volterraModeMatrix_zero_det_pos {c₁ c₂ r s d a : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd : 0 < d) (hpos : 0 < c₁ * r - s * d) :
    let xStar := volterraCoexistEq c₁ c₂ r s d 0
    let yStar := volterraCoexistEq c₁ c₂ r s d 1
    0 < (volterraModeMatrix c₁ c₂ s a xStar yStar 0).det := by
  dsimp only
  rw [volterraModeMatrix_det]
  obtain ⟨hx, hy⟩ := volterraCoexistEq_pos hc₁ hc₂ hd hpos
  simp only [add_zero, mul_one, zero_mul, zero_add]
  exact mul_pos (mul_pos hc₁ hy) (mul_pos hc₂ hx)

/-- Linear stability of the coexistence equilibrium $(x^*, y^*)$ in the uncoupled mode
$\Lambda = 0$ (`CarlettiFanelli.tex:321-322`). -/
theorem volterraModeMatrix_zero_stable {c₁ c₂ r s d a : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hs : 0 < s) (hd : 0 < d) (hpos : 0 < c₁ * r - s * d) :
    let xStar := volterraCoexistEq c₁ c₂ r s d 0
    let yStar := volterraCoexistEq c₁ c₂ r s d 1
    ¬ twoByTwoUnstable
      (Matrix.trace (volterraModeMatrix c₁ c₂ s a xStar yStar 0))
      (volterraModeMatrix c₁ c₂ s a xStar yStar 0).det := by
  dsimp only
  rw [twoByTwoUnstable_iff]
  push Not
  exact ⟨le_of_lt (volterraModeMatrix_zero_trace_neg hc₁ hs hd),
    le_of_lt (volterraModeMatrix_zero_det_pos hc₁ hc₂ hd hpos)⟩

/-- Linearized eigenmode matrix around the predator-free homogeneous equilibrium
$(\tilde{x}, \tilde{y}) = (0, r/s)$ (`CarlettiFanelli.tex:338-349`). -/
noncomputable def volterraPredatorFreeModeMatrix (c₁ c₂ r s d a Λ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![-d + c₁ * (r / s) * (1 + a * Λ), 0; -c₂ * (r / s) * (1 + Λ), -r * (1 + Λ)]

lemma volterraPredatorFreeModeMatrix_def (c₁ c₂ r s d a Λ : ℝ) :
    volterraPredatorFreeModeMatrix c₁ c₂ r s d a Λ =
      !![-d + c₁ * (r / s) * (1 + a * Λ), 0; -c₂ * (r / s) * (1 + Λ), -r * (1 + Λ)] := by
  unfold volterraPredatorFreeModeMatrix
  rfl

@[simp]
lemma volterraPredatorFreeModeMatrix_apply (c₁ c₂ r s d a Λ : ℝ) (i j : Fin 2) :
    volterraPredatorFreeModeMatrix c₁ c₂ r s d a Λ i j =
      !![-d + c₁ * (r / s) * (1 + a * Λ), 0; -c₂ * (r / s) * (1 + Λ), -r * (1 + Λ)] i j := by
  unfold volterraPredatorFreeModeMatrix
  rfl

/-- Identification of `volterraPredatorFreeModeMatrix` with the partial Jacobian combination
$\mathbf{J}_1 + \mathbf{J}_2 + \Lambda \mathbf{J}_2$ evaluated at $(0, r/s)$ when $s \neq 0$. -/
theorem volterraPredatorFreeModeMatrix_eq_jacobian {c₁ c₂ r s d a : ℝ} (hs : s ≠ 0) (Λ : ℝ) :
    volterraPredatorFreeModeMatrix c₁ c₂ r s d a Λ =
      volterraJacobianFst c₁ c₂ r s d a 0 (r / s) +
        volterraJacobianSnd c₁ c₂ s a 0 (r / s) +
        Λ • volterraJacobianSnd c₁ c₂ s a 0 (r / s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · ring
  · ring
  · field_simp [hs]
    ring

/-- Characteristic polynomial of the lower-triangular predator-free eigenmode matrix,
identifying its two eigenvalues $-d + c_1(r/s)(1 + a\Lambda)$ and $-r(1 + \Lambda)$
(`CarlettiFanelli.tex:338-349`). -/
theorem volterraPredatorFreeModeMatrix_charpoly (c₁ c₂ r s d a Λ μ : ℝ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - volterraPredatorFreeModeMatrix c₁ c₂ r s d a Λ).det =
      (μ - (-d + c₁ * (r / s) * (1 + a * Λ))) * (μ - (-r * (1 + Λ))) := by
  simp [Matrix.det_fin_two, volterraPredatorFreeModeMatrix_apply]

/-- At the symmetric team-hunting parameter $a = 1/2$ (`CarlettiFanelli.tex:348`), the two
eigenvalues of `volterraPredatorFreeModeMatrix` are
$-d + c_1(r/s)(1 + (1 - a)\Lambda)$ and $-r(1 + \Lambda)$. -/
theorem volterraPredatorFreeModeMatrix_charpoly_half (c₁ c₂ r s d Λ μ : ℝ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        volterraPredatorFreeModeMatrix c₁ c₂ r s d (1 / 2) Λ).det =
      (μ - (-d + c₁ * (r / s) * (1 + (1 - (1 / 2 : ℝ)) * Λ))) * (μ - (-r * (1 + Λ))) := by
  rw [volterraPredatorFreeModeMatrix_charpoly]
  norm_num

end VolterraLinearization

section BenchmarkInstability

/-- Concrete $2$-vertex hypergraph with vertex set $\{0, 1\}$ and a single size-$2$ hyperedge
$\{0, 1\}$, used to instantiate the higher-order Volterra benchmark (`CarlettiFanelli.tex:331-335`).
-/
def twoVertexEdgeHypergraph : Hypergraph (Fin 2) where
  vertexSet := Set.univ
  edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma twoVertexEdgeHypergraph_vertexSet : twoVertexEdgeHypergraph.vertexSet = Set.univ := by
  unfold twoVertexEdgeHypergraph
  rfl

lemma twoVertexEdgeHypergraph_edgeSet : twoVertexEdgeHypergraph.edgeSet = {Set.univ} := by
  unfold twoVertexEdgeHypergraph
  rfl

/-- Finite vertex-set instance for `twoVertexEdgeHypergraph`. -/
noncomputable instance instFintypeTwoVertexVertexSet :
    Fintype twoVertexEdgeHypergraph.vertexSet :=
  Fintype.ofFinite _

/-- Finite edge-set instance for `twoVertexEdgeHypergraph`. -/
noncomputable instance instFintypeTwoVertexEdgeSet : Fintype twoVertexEdgeHypergraph.edgeSet :=
  Fintype.ofFinite _

private def twoVertexV0 : twoVertexEdgeHypergraph.vertexSet := ⟨0, trivial⟩

private def twoVertexV1 : twoVertexEdgeHypergraph.vertexSet := ⟨1, trivial⟩

private lemma twoVertexV0_ne_v1 : twoVertexV0 ≠ twoVertexV1 := by
  intro h
  exact absurd (congrArg Subtype.val h) (by decide)

private lemma twoVertex_eq_v0_or_v1 (i : twoVertexEdgeHypergraph.vertexSet) :
    i = twoVertexV0 ∨ i = twoVertexV1 := by
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact Or.inl (Subtype.ext rfl)
  · exact Or.inr (Subtype.ext rfl)

private lemma univ_twoVertexEdge_verts :
    (Finset.univ : Finset twoVertexEdgeHypergraph.vertexSet) = {twoVertexV0, twoVertexV1} := by
  ext i
  rcases twoVertex_eq_v0_or_v1 i with rfl | rfl <;> simp

private def twoVertexOnlyEdge : twoVertexEdgeHypergraph.edgeSet :=
  ⟨Set.univ, Set.mem_singleton _⟩

private lemma univ_twoVertexEdge_edges :
    (Finset.univ : Finset twoVertexEdgeHypergraph.edgeSet) = {twoVertexOnlyEdge} := by
  ext α
  rcases α with ⟨s, hs⟩
  rw [twoVertexEdgeHypergraph_edgeSet, Set.mem_singleton_iff] at hs
  subst hs
  simp [twoVertexOnlyEdge]

private lemma powerWeight_three_halves_two :
    powerWeight (3 / 2) 2 = 2 * Real.sqrt 2 := by
  have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [powerWeight_apply, Nat.cast_ofNat, hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

private lemma powerWeight_three_halves_one :
    powerWeight (3 / 2) 1 = 1 := by
  simp [powerWeight_apply]

private lemma twoVertexEdgeHypergraph_weightedAdj_offDiag
    {i j : twoVertexEdgeHypergraph.vertexSet} (hij : i ≠ j) :
    weightedAdjMatrix twoVertexEdgeHypergraph (powerWeight (3 / 2)) i j = 2 * Real.sqrt 2 := by
  rw [weightedAdjMatrix_apply_of_ne twoVertexEdgeHypergraph _ hij, rawWeightedAdjMatrix_apply,
    univ_twoVertexEdge_edges, Finset.sum_singleton]
  have hi : (i : Fin 2) ∈ (twoVertexOnlyEdge : Set (Fin 2)) := Set.mem_univ _
  have hj : (j : Fin 2) ∈ (twoVertexOnlyEdge : Set (Fin 2)) := Set.mem_univ _
  have hcard : (twoVertexOnlyEdge : Set (Fin 2)).ncard = 2 := by
    simp [twoVertexOnlyEdge, Set.ncard_univ]
  rw [incidenceMatrix_apply_of_mem twoVertexEdgeHypergraph hi,
    incidenceMatrix_apply_of_mem twoVertexEdgeHypergraph hj, hcard, powerWeight_three_halves_two]
  ring

/-- On `twoVertexEdgeHypergraph` with power-law weight $\varphi(c) = c^{3/2}$ ($\sigma = 1.5$,
`CarlettiFanelli.tex:334`), every vertex has weighted degree $d_i = 1 + 2\sqrt{2} > 0$. -/
theorem twoVertexEdgeHypergraph_nodeWeightedDegree (i : twoVertexEdgeHypergraph.vertexSet) :
    nodeWeightedDegree twoVertexEdgeHypergraph (powerWeight (3 / 2)) i = 1 + 2 * Real.sqrt 2 ∧
      0 < nodeWeightedDegree twoVertexEdgeHypergraph (powerWeight (3 / 2)) i := by
  have hdeg :
      nodeWeightedDegree twoVertexEdgeHypergraph (powerWeight (3 / 2)) i = 1 + 2 * Real.sqrt 2 := by
    rw [nodeWeightedDegree_def, univ_twoVertexEdge_verts, Finset.sum_pair twoVertexV0_ne_v1]
    rcases twoVertex_eq_v0_or_v1 i with rfl | rfl
    · rw [weightedAdjMatrix_apply_diag, powerWeight_three_halves_one,
        twoVertexEdgeHypergraph_weightedAdj_offDiag twoVertexV0_ne_v1]
    · rw [twoVertexEdgeHypergraph_weightedAdj_offDiag twoVertexV0_ne_v1.symm,
        weightedAdjMatrix_apply_diag, powerWeight_three_halves_one]
      ring
  refine ⟨hdeg, ?_⟩
  rw [hdeg]
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Spectral witness on `twoVertexEdgeHypergraph` with $\varphi(c) = c^{3/2}$:
the antisymmetric mode $\mathbf{w} = (1, -1)^\top$ is an eigenvector of both
$\mathcal{L}^{\mathit{sym}}$ and $\mathcal{L}$ with eigenvalue
$\Lambda = -\frac{4\sqrt{2}}{1 + 2\sqrt{2}} \in (-2, -1)$, and $\Lambda$ appears in
`hS.eigenvalues` (`CarlettiFanelli.tex:322-335`). -/
theorem twoVertexEdgeHypergraph_symConsensusLaplacian_eigenpair
    (hS : (symConsensusLaplacian twoVertexEdgeHypergraph (powerWeight (3 / 2))).IsHermitian) :
    let Λ : ℝ := -(4 * Real.sqrt 2) / (1 + 2 * Real.sqrt 2)
    let w : twoVertexEdgeHypergraph.vertexSet → ℝ :=
      fun i ↦ if (i : Fin 2) = 0 then 1 else -1
    (-2 < Λ ∧ Λ < -1) ∧
      symConsensusLaplacian twoVertexEdgeHypergraph (powerWeight (3 / 2)) *ᵥ w = Λ • w ∧
      consensusHyperLaplacian twoVertexEdgeHypergraph (powerWeight (3 / 2)) *ᵥ w = Λ • w ∧
      ∃ k : twoVertexEdgeHypergraph.vertexSet, hS.eigenvalues k = Λ := by
  dsimp only
  set S : Matrix twoVertexEdgeHypergraph.vertexSet twoVertexEdgeHypergraph.vertexSet ℝ :=
    symConsensusLaplacian twoVertexEdgeHypergraph (powerWeight (3 / 2))
  set Λ : ℝ := -(4 * Real.sqrt 2) / (1 + 2 * Real.sqrt 2)
  set w : twoVertexEdgeHypergraph.vertexSet → ℝ := fun i ↦ if (i : Fin 2) = 0 then 1 else -1
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt_one : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd_pos : 0 < 1 + 2 * Real.sqrt 2 := by linarith
  have hd_ne : 1 + 2 * Real.sqrt 2 ≠ 0 := ne_of_gt hd_pos
  have hS00 : S twoVertexV0 twoVertexV0 = -(2 * Real.sqrt 2) / (1 + 2 * Real.sqrt 2) := by
    simp only [S, symConsensusLaplacian_apply, weightedAdjMatrix_apply_diag,
      powerWeight_three_halves_one, (twoVertexEdgeHypergraph_nodeWeightedDegree _).1,
      Real.sqrt_mul_self (le_of_lt hd_pos), ↓reduceIte]
    field_simp [hd_ne]
    ring
  have hS11 : S twoVertexV1 twoVertexV1 = -(2 * Real.sqrt 2) / (1 + 2 * Real.sqrt 2) := by
    simp only [S, symConsensusLaplacian_apply, weightedAdjMatrix_apply_diag,
      powerWeight_three_halves_one, (twoVertexEdgeHypergraph_nodeWeightedDegree _).1,
      Real.sqrt_mul_self (le_of_lt hd_pos), ↓reduceIte]
    field_simp [hd_ne]
    ring
  have hS01 : S twoVertexV0 twoVertexV1 = (2 * Real.sqrt 2) / (1 + 2 * Real.sqrt 2) := by
    simp only [S, symConsensusLaplacian_apply,
      twoVertexEdgeHypergraph_weightedAdj_offDiag twoVertexV0_ne_v1,
      (twoVertexEdgeHypergraph_nodeWeightedDegree _).1,
      Real.sqrt_mul_self (le_of_lt hd_pos), twoVertexV0_ne_v1, ↓reduceIte, sub_zero]
  have hS10 : S twoVertexV1 twoVertexV0 = (2 * Real.sqrt 2) / (1 + 2 * Real.sqrt 2) := by
    simp only [S, symConsensusLaplacian_apply,
      twoVertexEdgeHypergraph_weightedAdj_offDiag twoVertexV0_ne_v1.symm,
      (twoVertexEdgeHypergraph_nodeWeightedDegree _).1,
      Real.sqrt_mul_self (le_of_lt hd_pos), twoVertexV0_ne_v1.symm, ↓reduceIte, sub_zero]
  have hw0 : w twoVertexV0 = 1 := rfl
  have hw1 : w twoVertexV1 = -1 := rfl
  have hbounds : -2 < Λ ∧ Λ < -1 := by
    refine ⟨?_, ?_⟩
    · dsimp [Λ]
      rw [lt_div_iff₀ hd_pos]
      linarith
    · dsimp [Λ]
      rw [div_lt_iff₀ hd_pos]
      linarith
  have hSw : S *ᵥ w = Λ • w := by
    ext i
    rcases twoVertex_eq_v0_or_v1 i with rfl | rfl
    · simp only [Matrix.mulVec, dotProduct, univ_twoVertexEdge_verts,
        Finset.sum_pair twoVertexV0_ne_v1, Pi.smul_apply, smul_eq_mul, hw0, hw1]
      rw [hS00, hS01]
      dsimp [Λ]
      ring
    · simp only [Matrix.mulVec, dotProduct, univ_twoVertexEdge_verts,
        Finset.sum_pair twoVertexV0_ne_v1, Pi.smul_apply, smul_eq_mul, hw0, hw1]
      rw [hS10, hS11]
      dsimp [Λ]
      ring
  have hLw :
      consensusHyperLaplacian twoVertexEdgeHypergraph (powerWeight (3 / 2)) *ᵥ w = Λ • w := by
    have hdeg_pos :
        ∀ i : twoVertexEdgeHypergraph.vertexSet,
          0 < nodeWeightedDegree twoVertexEdgeHypergraph (powerWeight (3 / 2)) i :=
      fun i ↦ (twoVertexEdgeHypergraph_nodeWeightedDegree i).2
    have htrans := consensusHyperLaplacian_mulVec_of_symConsensusLaplacian
      twoVertexEdgeHypergraph (powerWeight (3 / 2)) hdeg_pos hSw
    have hscale :
        (fun i : twoVertexEdgeHypergraph.vertexSet ↦
          (Real.sqrt (nodeWeightedDegree twoVertexEdgeHypergraph (powerWeight (3 / 2)) i))⁻¹ *
            w i) =
          (Real.sqrt (1 + 2 * Real.sqrt 2))⁻¹ • w := by
      ext i
      simp [(twoVertexEdgeHypergraph_nodeWeightedDegree i).1]
    rw [hscale, Matrix.mulVec_smul, smul_smul, mul_comm Λ, ← smul_smul] at htrans
    have hsqrt_d_ne : Real.sqrt (1 + 2 * Real.sqrt 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hd_pos)
    ext i
    have hi := congrArg (fun f ↦ Real.sqrt (1 + 2 * Real.sqrt 2) * f i) htrans
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsqrt_d_ne, one_mul] at hi
    exact hi
  have hex_eig : ∃ k : twoVertexEdgeHypergraph.vertexSet, hS.eigenvalues k = Λ := by
    have htr : Matrix.trace S = hS.eigenvalues twoVertexV0 + hS.eigenvalues twoVertexV1 := by
      have h := hS.trace_eq_sum_eigenvalues
      simp only [univ_twoVertexEdge_verts, Finset.sum_pair twoVertexV0_ne_v1,
        RCLike.ofReal_real_eq_id, id_eq] at h
      exact h
    have hdet : S.det = hS.eigenvalues twoVertexV0 * hS.eigenvalues twoVertexV1 := by
      have h := hS.det_eq_prod_eigenvalues
      simp only [univ_twoVertexEdge_verts, Finset.prod_pair twoVertexV0_ne_v1,
        RCLike.ofReal_real_eq_id, id_eq] at h
      exact h
    have htr_val : Matrix.trace S = Λ := by
      simp only [Matrix.trace, Matrix.diag, univ_twoVertexEdge_verts,
        Finset.sum_pair twoVertexV0_ne_v1]
      rw [hS00, hS11]
      dsimp [Λ]
      ring
    have hdet_val : S.det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨fun _ ↦ 1, ?_, ?_⟩
      · intro h0
        have := congrFun h0 twoVertexV0
        norm_num at this
      · ext i
        rcases twoVertex_eq_v0_or_v1 i with rfl | rfl
        · simp only [Matrix.mulVec, dotProduct, univ_twoVertexEdge_verts,
            Finset.sum_pair twoVertexV0_ne_v1, mul_one, Pi.zero_apply]
          rw [hS00, hS01]
          ring
        · simp only [Matrix.mulVec, dotProduct, univ_twoVertexEdge_verts,
            Finset.sum_pair twoVertexV0_ne_v1, mul_one, Pi.zero_apply]
          rw [hS10, hS11]
          ring
    have hprod0 : hS.eigenvalues twoVertexV0 * hS.eigenvalues twoVertexV1 = 0 := by
      rw [← hdet, hdet_val]
    rcases mul_eq_zero.mp hprod0 with he0 | he1
    · refine ⟨twoVertexV1, ?_⟩
      linarith
    · refine ⟨twoVertexV0, ?_⟩
      linarith
  exact ⟨hbounds, hSw, hLw, hex_eig⟩

/-- **Benchmark pattern-formation theorem (`CarlettiFanelli.tex:321-336`)**: on the concrete
$2$-vertex size-$2$ hypergraph `twoVertexEdgeHypergraph` with power-law weight
$\varphi(c) = c^{3/2}$ ($\sigma = 1.5$) and ecological parameters
$c_1 = 2, c_2 = 13, r = 1, s = 1, d = 1/2, a = 1/2$:
1. Every vertex has strictly positive weighted degree $d_i = 1 + 2\sqrt{2} > 0$.
2. The homogeneous coexistence equilibrium $(x^*, y^*) = (3/52, 1/4)$ is linearly stable in the
   uncoupled mode $\Lambda = 0$.
3. The consensus Laplacian $\mathcal{L}$ admits the non-homogeneous eigenmode $\mathbf{w} =
   (1, -1)^\top$ with eigenvalue $\Lambda = -\frac{4\sqrt{2}}{1 + 2\sqrt{2}} \in (-2, -1)$, at
   which $\det \mathbf{J}^{(\alpha)} < 0$ and `twoByTwoUnstable` holds. -/
theorem volterra_benchmark_pattern_formation :
    let H := twoVertexEdgeHypergraph
    let φ := powerWeight (3 / 2)
    let xStar := volterraCoexistEq 2 13 1 1 (1 / 2) 0
    let yStar := volterraCoexistEq 2 13 1 1 (1 / 2) 1
    let Λ : ℝ := -(4 * Real.sqrt 2) / (1 + 2 * Real.sqrt 2)
    (∀ i : H.vertexSet, 0 < nodeWeightedDegree H φ i) ∧
      ¬ twoByTwoUnstable
        (Matrix.trace (volterraModeMatrix 2 13 1 (1 / 2) xStar yStar 0))
        (volterraModeMatrix 2 13 1 (1 / 2) xStar yStar 0).det ∧
      (-2 < Λ ∧ Λ < -1) ∧
      (volterraModeMatrix 2 13 1 (1 / 2) xStar yStar Λ).det < 0 ∧
      twoByTwoUnstable
        (Matrix.trace (volterraModeMatrix 2 13 1 (1 / 2) xStar yStar Λ))
        (volterraModeMatrix 2 13 1 (1 / 2) xStar yStar Λ).det := by
  dsimp only
  set xStar := volterraCoexistEq 2 13 1 1 (1 / 2) 0
  set yStar := volterraCoexistEq 2 13 1 1 (1 / 2) 1
  set Λ : ℝ := -(4 * Real.sqrt 2) / (1 + 2 * Real.sqrt 2)
  have hS := isHermitian_symConsensusLaplacian twoVertexEdgeHypergraph (powerWeight (3 / 2))
  obtain ⟨hbounds, _, _, _⟩ := twoVertexEdgeHypergraph_symConsensusLaplacian_eigenpair hS
  have hx : xStar = 3 / 52 := volterraCoexistEq_benchmark.1
  have hy : yStar = 1 / 4 := volterraCoexistEq_benchmark.2
  have hdet_neg : (volterraModeMatrix 2 13 1 (1 / 2) xStar yStar Λ).det < 0 := by
    rw [volterraModeMatrix_det, hx, hy]
    have hfac :
        (2 : ℝ) * (1 / 4) * (1 + Λ) *
            (Λ * (13 * (3 / 52) * (1 - 1 / 2) - (1 / 2) * 1 * (1 / 4)) + 13 * (3 / 52)) =
          (1 / 8) * (1 + Λ) * (Λ + 3) := by
      ring
    rw [hfac]
    have h1 : 1 + Λ < 0 := by linarith [hbounds.2]
    have h2 : 0 < Λ + 3 := by linarith [hbounds.1]
    nlinarith
  refine ⟨fun i ↦ (twoVertexEdgeHypergraph_nodeWeightedDegree i).2, ?_, hbounds, hdet_neg, ?_⟩
  · exact volterraModeMatrix_zero_stable (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact (twoByTwoUnstable_iff _ _).mpr (Or.inr hdet_neg)

end BenchmarkInstability

end Papers.arxiv_2104_01973

end

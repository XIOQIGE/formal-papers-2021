module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Peimeng Yin, "Energy stable
   Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows",
   arXiv:2101.00152, https://arxiv.org/abs/2101.00152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_00152.LEQRKScheme

import Mathlib.Tactic.FinCases

/-!
# Predictor-Corrector LEQRK-DG-PC Scheme and Full Time-Stepping Evolution

This module formalizes the $s$-stage prediction-correction Runge–Kutta discontinuous Galerkin
scheme (LEQRK-DG-PC, Scheme 3.2), including the $(s + 2)$-point Lagrange stage predictions
$(u_{ih}^0, U_{ih}^0)$, the iterative linear prediction loop, the $L^\infty$ stopping criterion,
the corrected Scheme 3.1 update, Remark 3.5 ($L = 0$ reduction to Scheme 3.1), and multi-step
energy stability under standard Lean axioms for Hailiang Liu and Peimeng Yin, *Energy stable
Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows*
(`arXiv:2101.00152v1`).

## Main declarations

* `Papers.arxiv_2101_00152.LEQRKDGPCPredictIter`,
  `Papers.arxiv_2101_00152.IsLEQRKDGPCPredictSweep`,
  `Papers.arxiv_2101_00152.existsUnique_isLEQRKDGPCPredictSweep`,
  `Papers.arxiv_2101_00152.leqrkDGPCPredictSweep`:
  single prediction sweep `(3.17)`–`(3.18)` and its unique solvability for any algebraically
  stable tableau with $b_i > 0$ and $\tau > 0$.
* `Papers.arxiv_2101_00152.stageLInfDiffENorm`,
  `Papers.arxiv_2101_00152.lpEssSupNorm`,
  `Papers.arxiv_2101_00152.stageLInfDiffNorm`,
  `Papers.arxiv_2101_00152.stageLInfDiffENorm_lt_ofReal_iff_stageLInfDiffNorm_lt`,
  `Papers.arxiv_2101_00152.leqrkDGPCPredictLoop`,
  `Papers.arxiv_2101_00152.leqrkDGPCPredictLoop_zero`:
  iterative prediction loop of up to $L$ sweeps with extended-real $L^\infty$ stopping test
  $\max_i \|\tilde{u}_{ih}^{m+1} - \tilde{u}_{ih}^m\|_{L^\infty} < \mathrm{Tol}$ (guarded against
  $\infty$-norm truncation, and proved equivalent to the finite real `sup'` norm under `MemLp _ ∞`
  and on `dgSubmodule`) and exact $L = 0$ identity.
* `Papers.arxiv_2101_00152.LEQRKDGPCStepIterate`,
  `Papers.arxiv_2101_00152.IsLEQRKDGPCPredictResult`,
  `Papers.arxiv_2101_00152.isLEQRKDGPCPredictResult_iff_eq_loop`,
  `Papers.arxiv_2101_00152.IsLEQRKDGPCStep`,
  `Papers.arxiv_2101_00152.leqrkDGPCStep`,
  `Papers.arxiv_2101_00152.existsUnique_isLEQRKDGPCStep`,
  `Papers.arxiv_2101_00152.existsUnique_isLEQRKDGPCStep_dgSubmodule`,
  `Papers.arxiv_2101_00152.discreteEnergy_le_of_isLEQRKDGPCStep`,
  `Papers.arxiv_2101_00152.discreteEnergy_le_of_isLEQRKDGPCStep_dgSubmodule`,
  `Papers.arxiv_2101_00152.isLEQRKDGPCStep_zero_iff`:
  relational prediction loop, full LEQRK-DG-PC step iterate, unique solvability, unconditional
  energy stability, and exact reduction to Scheme 3.1 at $L = 0$ (Remark 3.5).
* `Papers.arxiv_2101_00152.LEQRKDGPCHistory`,
  `Papers.arxiv_2101_00152.leqrkDGPCEvolve`,
  `Papers.arxiv_2101_00152.discreteEnergy_leqrkDGPCEvolve_antitone`:
  full time-stepping trajectory from initial data $(u_h^0, U_h^0)$ with $(s + 2)$-point Lagrange
  history extrapolation and global discrete energy decay.

## Source correspondence

In `LEQRK-DG-PC.tex` (`arXiv:2101.00152v1`):

* Section 3.2, equations `(3.17)`–`(3.18)` and Scheme 3.2:
  `LEQRKDGPCPredictIter`, `IsLEQRKDGPCPredictSweep`, `existsUnique_isLEQRKDGPCPredictSweep`,
  `stageLInfDiffENorm`, `leqrkDGPCPredictLoop`, `LEQRKDGPCStepIterate`, `IsLEQRKDGPCStep`,
  `leqrkDGPCStep`, `existsUnique_isLEQRKDGPCStep`, `discreteEnergy_le_of_isLEQRKDGPCStep`.
* Section 3.2, Remark 3.5: `isLEQRKDGPCStep_zero_iff`, `leqrkDGPCStep_zero_corr_eq`.
* Section 3.1 / 3.2 time-stepping initialization and $(s + 2)$-point Lagrange extrapolation:
  `LEQRKDGPCHistory`, `leqrkDGPCEvolveInit`, `leqrkDGPCEvolveStep`, `leqrkDGPCEvolve`,
  `discreteEnergy_leqrkDGPCEvolve_antitone`.

## Formalization notes

See `Papers/arxiv_2101_00152/ContinuousFlow.lean`,
`Papers/arxiv_2101_00152/LEQRKSchemeRemarks.lean`, and `Papers/arxiv_2101_00152/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00152

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. $L^\infty$ Stopping Criterion on $L^2(\mu)$ and `dgSubmodule` -/

section LInfNormOnDG

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Extended-real stagewise $L^\infty$ stopping norm
$\sup_{i \in \mathrm{Fin}\, s} \mathrm{eLpNorm}(\tilde{u}_i^{\mathrm{next}} -
\tilde{u}_i^{\mathrm{prev}}, \infty, \mu) \in [0, \infty]$.
Using `ℝ≥0∞` avoids `ENNReal.toReal ⊤ = 0` truncation on general $L^2(\mu)$ subspaces. -/
def stageLInfDiffENorm {s : ℕ} (uNext uPrev : Fin s → Lp ℝ 2 μ) : ℝ≥0∞ :=
  Finset.univ.sup fun i : Fin s ↦ eLpNorm ((uNext i - uPrev i : Lp ℝ 2 μ) : α → ℝ) (∞ : ℝ≥0∞) μ

theorem stageLInfDiffENorm_def {s : ℕ} (uNext uPrev : Fin s → Lp ℝ 2 μ) :
    stageLInfDiffENorm uNext uPrev =
      Finset.univ.sup fun i : Fin s ↦
        eLpNorm ((uNext i - uPrev i : Lp ℝ 2 μ) : α → ℝ) (∞ : ℝ≥0∞) μ := rfl

@[simp, grind =]
theorem stageLInfDiffENorm_self {s : ℕ} (u : Fin s → Lp ℝ 2 μ) :
    stageLInfDiffENorm u u = 0 := by
  rw [stageLInfDiffENorm_def]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) zero_le
  rw [sub_self]
  exact ((eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 μ)).trans (by simp)).le

theorem stageLInfDiffENorm_lt_ofReal_iff {s : ℕ} (uNext uPrev : Fin s → Lp ℝ 2 μ) {tol : ℝ} :
    stageLInfDiffENorm uNext uPrev < ENNReal.ofReal tol ↔
      0 < tol ∧ ∀ i : Fin s,
        eLpNorm ((uNext i - uPrev i : Lp ℝ 2 μ) : α → ℝ) (∞ : ℝ≥0∞) μ < ENNReal.ofReal tol := by
  by_cases htol : 0 < tol
  · have hpos : 0 < ENNReal.ofReal tol := ENNReal.ofReal_pos.mpr htol
    rw [stageLInfDiffENorm_def, Finset.sup_lt_iff hpos]
    exact ⟨fun h ↦ ⟨htol, fun i ↦ h i (Finset.mem_univ i)⟩, fun ⟨_, h⟩ i _ ↦ h i⟩
  · have h0 : ENNReal.ofReal tol = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp htol)
    rw [h0]
    exact ⟨fun h ↦ absurd h not_lt_zero, fun ⟨hp, _⟩ ↦ absurd hp htol⟩

/-- Real-valued essential supremum norm $\|v\|_{L^\infty(\mu)}$ for $v \in L^2(\mu)$ guarded by
`MemLp (v : α → ℝ) ∞ μ` so that `eLpNorm v ∞ μ < ∞`. -/
def lpEssSupNorm {v : Lp ℝ 2 μ} (_hv : MemLp (v : α → ℝ) (∞ : ℝ≥0∞) μ) : ℝ :=
  (eLpNorm (v : α → ℝ) (∞ : ℝ≥0∞) μ).toReal

theorem lpEssSupNorm_def {v : Lp ℝ 2 μ} (hv : MemLp (v : α → ℝ) (∞ : ℝ≥0∞) μ) :
    lpEssSupNorm hv = (eLpNorm (v : α → ℝ) (∞ : ℝ≥0∞) μ).toReal := rfl

theorem lpEssSupNorm_nonneg {v : Lp ℝ 2 μ} (hv : MemLp (v : α → ℝ) (∞ : ℝ≥0∞) μ) :
    0 ≤ lpEssSupNorm hv := ENNReal.toReal_nonneg

@[simp, grind =]
theorem ofReal_lpEssSupNorm {v : Lp ℝ 2 μ} (hv : MemLp (v : α → ℝ) (∞ : ℝ≥0∞) μ) :
    ENNReal.ofReal (lpEssSupNorm hv) = eLpNorm (v : α → ℝ) (∞ : ℝ≥0∞) μ :=
  ENNReal.ofReal_toReal hv.eLpNorm_lt_top.ne

/-- Finite real-valued stagewise $L^\infty$ stopping norm
$\max_{i \in \mathrm{Fin}\, s} \|\tilde{u}_{i}^{\mathrm{next}} -
\tilde{u}_{i}^{\mathrm{prev}}\|_{L^\infty(\mu)}$ (`0` when `s = 0`), guarded by stagewise
`MemLp _ ∞ μ`. -/
def stageLInfDiffNorm {s : ℕ} {uNext uPrev : Fin s → Lp ℝ 2 μ}
    (hdiff : ∀ i : Fin s, MemLp ((uNext i - uPrev i : Lp ℝ 2 μ) : α → ℝ) (∞ : ℝ≥0∞) μ) : ℝ :=
  if h : 0 < s then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i : Fin s ↦ lpEssSupNorm (hdiff i))
  else 0

theorem stageLInfDiffNorm_def {s : ℕ} {uNext uPrev : Fin s → Lp ℝ 2 μ}
    (hdiff : ∀ i : Fin s, MemLp ((uNext i - uPrev i : Lp ℝ 2 μ) : α → ℝ) (∞ : ℝ≥0∞) μ) :
    stageLInfDiffNorm hdiff =
      if h : 0 < s then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i : Fin s ↦ lpEssSupNorm (hdiff i))
      else 0 := rfl

theorem stageLInfDiffNorm_nonneg {s : ℕ} {uNext uPrev : Fin s → Lp ℝ 2 μ}
    (hdiff : ∀ i : Fin s, MemLp ((uNext i - uPrev i : Lp ℝ 2 μ) : α → ℝ) (∞ : ℝ≥0∞) μ) :
    0 ≤ stageLInfDiffNorm hdiff := by
  rw [stageLInfDiffNorm_def]
  split_ifs with h
  · exact (lpEssSupNorm_nonneg _).trans
      (Finset.le_sup' (fun i : Fin s ↦ lpEssSupNorm (hdiff i)) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

theorem stageLInfDiffNorm_lt_iff {s : ℕ} (hs : 0 < s) {uNext uPrev : Fin s → Lp ℝ 2 μ}
    (hdiff : ∀ i : Fin s, MemLp ((uNext i - uPrev i : Lp ℝ 2 μ) : α → ℝ) (∞ : ℝ≥0∞) μ)
    {tol : ℝ} :
    stageLInfDiffNorm hdiff < tol ↔ ∀ i : Fin s, lpEssSupNorm (hdiff i) < tol := by
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  rw [stageLInfDiffNorm_def, dite_eq_left hs]
  exact (Finset.sup'_lt_iff hne).trans (by simp)

/-- Whenever `0 < s` and every stage difference lies in $L^\infty(\mu)$, the extended-real
stopping test `stageLInfDiffENorm uNext uPrev < ENNReal.ofReal tol` is strictly equivalent to the
real-valued maximum norm bound `stageLInfDiffNorm hdiff < tol`. -/
theorem stageLInfDiffENorm_lt_ofReal_iff_stageLInfDiffNorm_lt {s : ℕ} (hs : 0 < s)
    {uNext uPrev : Fin s → Lp ℝ 2 μ}
    (hdiff : ∀ i : Fin s, MemLp ((uNext i - uPrev i : Lp ℝ 2 μ) : α → ℝ) (∞ : ℝ≥0∞) μ)
    {tol : ℝ} :
    stageLInfDiffENorm uNext uPrev < ENNReal.ofReal tol ↔ stageLInfDiffNorm hdiff < tol := by
  rw [stageLInfDiffENorm_lt_ofReal_iff, stageLInfDiffNorm_lt_iff hs hdiff]
  constructor
  · rintro ⟨htol, h⟩ i
    have hi := h i
    rw [← ofReal_lpEssSupNorm (hdiff i)] at hi
    exact (ENNReal.ofReal_lt_ofReal_iff htol).mp hi
  · intro h
    have htol : 0 < tol := (lpEssSupNorm_nonneg (hdiff ⟨0, hs⟩)).trans_lt (h ⟨0, hs⟩)
    refine ⟨htol, fun i ↦ ?_⟩
    rw [← ofReal_lpEssSupNorm (hdiff i)]
    exact (ENNReal.ofReal_lt_ofReal_iff htol).mpr (h i)

/-- Every difference of broken-polynomial DG functions in `dgSubmodule hmesh k` belongs to
$L^\infty(\Omega)$. -/
theorem memLp_top_sub_dgSubmodule {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (v w : dgSubmodule hmesh k) :
    MemLp (((v : Lp ℝ 2 (volume.restrict Ω)) - (w : Lp ℝ 2 (volume.restrict Ω)) :
        Lp ℝ 2 (volume.restrict Ω)) : Euc[d] → ℝ)
      (∞ : ℝ≥0∞) (volume.restrict Ω) :=
  ((memLp_top_dgSubmodule hmesh k v).sub (memLp_top_dgSubmodule hmesh k w)).ae_eq
    (Lp.coeFn_sub (v : Lp ℝ 2 (volume.restrict Ω)) (w : Lp ℝ 2 (volume.restrict Ω))).symm

/-- On `dgSubmodule hmesh k` with `0 < s`, the extended-real stopping condition in
`leqrkDGPCPredictLoop` coincides identically with the finite real `stageLInfDiffNorm` bound. -/
theorem stageLInfDiffENorm_dgSubmodule_lt_ofReal_iff {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {s : ℕ} (hs : 0 < s) (uNext uPrev : Fin s → dgSubmodule hmesh k) {tol : ℝ} :
    stageLInfDiffENorm (fun i ↦ (uNext i : Lp ℝ 2 (volume.restrict Ω)))
        (fun i ↦ (uPrev i : Lp ℝ 2 (volume.restrict Ω))) < ENNReal.ofReal tol ↔
      stageLInfDiffNorm (fun i ↦ memLp_top_sub_dgSubmodule hmesh k (uNext i) (uPrev i)) < tol :=
  stageLInfDiffENorm_lt_ofReal_iff_stageLInfDiffNorm_lt hs _

end LInfNormOnDG

/-! ### 2. Single Prediction Sweep (Scheme 3.2, Eqs. (3.17)–(3.18)) -/

section PredictionSweep

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Stage iterate produced by one prediction sweep `(uPrev, auxPrev) ↦ (ξ, qTilde, uTilde, l,
auxRaw, auxTilde)` of the LEQRK-DG-PC predictor iteration. -/
@[ext]
structure LEQRKDGPCPredictIter (Vh : Submodule ℝ (Lp ℝ 2 μ)) (s : ℕ) where
  /-- Predicted velocity stage increments $\xi_{ih}^{m+1} \in V_h$. -/
  ξ : Fin s → Vh
  /-- Predicted chemical potential stages $\tilde{q}_{ih}^{m+1} \in V_h$. -/
  qTilde : Fin s → Vh
  /-- Updated predicted states $\tilde{u}_{ih}^{m+1} \in V_h$. -/
  uTilde : Fin s → Vh
  /-- Predicted auxiliary stage increments $l_i^{m+1} \in L^2(\mu)$. -/
  l : Fin s → Lp ℝ 2 μ
  /-- Pre-projection auxiliary stages $\tilde{U}_i^{m+1} \in L^2(\mu)$. -/
  auxRaw : Fin s → Lp ℝ 2 μ
  /-- Projected auxiliary stages $\tilde{U}_{ih}^{m+1} = \Pi \tilde{U}_i^{m+1} \in V_h$. -/
  auxTilde : Fin s → Vh

/-- Defining equations for one prediction iteration `m ↦ m + 1` of the LEQRK-DG-PC predictor:
1. $\langle \xi_{ih}^{m+1}, \phi \rangle = -G(\tilde{q}_{ih}^{m+1}, \phi) -
   \langle H(\tilde{u}_{ih}^m) \tilde{U}_{ih}^m, \phi \rangle$,
2. $\langle \tilde{q}_{ih}^{m+1}, \psi \rangle = G(\tilde{u}_{ih}^{m+1}, \psi)$,
3. $\tilde{u}_{ih}^{m+1} = u_h^n + \tau \sum_{j=1}^s a_{ij} \xi_{jh}^{m+1}$,
4. $l_i^{m+1} = \frac{1}{2} H(\tilde{u}_{ih}^{m+1}) \xi_{ih}^{m+1}$,
5. $\tilde{U}_i^{m+1} = U_h^n + \tau \sum_{j=1}^s a_{ij} l_j^{m+1}$, and
6. $\tilde{U}_{ih}^{m+1} = \Pi \tilde{U}_i^{m+1}$. -/
def IsLEQRKDGPCPredictSweep {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (uPrev auxPrev : Fin s → Vh)
    (iter : LEQRKDGPCPredictIter Vh s) : Prop :=
  let : Vh.HasOrthogonalProjection :=
    let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
    inferInstance
  (∀ i : Fin s, ∀ φ : Vh,
    ⟪(iter.ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
      -G (iter.qTilde i) φ -
        ⟪lpSmulTop (hH_of_mem (uPrev i)) (auxPrev i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ) ∧
  (∀ i : Fin s, ∀ ψ : Vh,
    ⟪(iter.qTilde i : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (iter.uTilde i) ψ) ∧
  (∀ i : Fin s, iter.uTilde i = u_n + τ • ∑ j : Fin s, T.matrix i j • iter.ξ j) ∧
  (∀ i : Fin s, iter.l i =
    (1 / 2 : ℝ) • lpSmulTop (hH_of_mem (iter.uTilde i)) (iter.ξ i : Lp ℝ 2 μ)) ∧
  (∀ i : Fin s, iter.auxRaw i = (U_nh : Lp ℝ 2 μ) + τ • ∑ j : Fin s, T.matrix i j • iter.l j) ∧
  (∀ i : Fin s, iter.auxTilde i = Vh.orthogonalProjectionOnto (iter.auxRaw i))

theorem isLEQRKDGPCPredictSweep_def {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    {s : ℕ} (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (uPrev auxPrev : Fin s → Vh)
    (iter : LEQRKDGPCPredictIter Vh s) :
    IsLEQRKDGPCPredictSweep T G τ H hH_of_mem u_n U_nh uPrev auxPrev iter =
      (let : Vh.HasOrthogonalProjection :=
        let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
        inferInstance
      (∀ i : Fin s, ∀ φ : Vh,
        ⟪(iter.ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
          -G (iter.qTilde i) φ -
            ⟪lpSmulTop (hH_of_mem (uPrev i)) (auxPrev i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ) ∧
      (∀ i : Fin s, ∀ ψ : Vh,
        ⟪(iter.qTilde i : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = G (iter.uTilde i) ψ) ∧
      (∀ i : Fin s, iter.uTilde i = u_n + τ • ∑ j : Fin s, T.matrix i j • iter.ξ j) ∧
      (∀ i : Fin s, iter.l i =
        (1 / 2 : ℝ) • lpSmulTop (hH_of_mem (iter.uTilde i)) (iter.ξ i : Lp ℝ 2 μ)) ∧
      (∀ i : Fin s, iter.auxRaw i = (U_nh : Lp ℝ 2 μ) + τ • ∑ j : Fin s, T.matrix i j • iter.l j) ∧
      (∀ i : Fin s, iter.auxTilde i = Vh.orthogonalProjectionOnto (iter.auxRaw i))) :=
  rfl

/-- Construct `LEQRKDGPCPredictIter` explicitly from stage increments `ξ : Fin s → Vh`. -/
def predictIterOfStages {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (ξ : Fin s → Vh) : LEQRKDGPCPredictIter Vh s :=
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  let uTilde : Fin s → Vh := fun i ↦ u_n + τ • ∑ j : Fin s, T.matrix i j • ξ j
  let qTilde : Fin s → Vh := fun i ↦ dgDiscreteOp G (uTilde i)
  let l : Fin s → Lp ℝ 2 μ := fun i ↦
    (1 / 2 : ℝ) • lpSmulTop (hH_of_mem (uTilde i)) (ξ i : Lp ℝ 2 μ)
  let auxRaw : Fin s → Lp ℝ 2 μ := fun i ↦
    (U_nh : Lp ℝ 2 μ) + τ • ∑ j : Fin s, T.matrix i j • l j
  let auxTilde : Fin s → Vh := fun i ↦ Vh.orthogonalProjectionOnto (auxRaw i)
  { ξ := ξ
    qTilde := qTilde
    uTilde := uTilde
    l := l
    auxRaw := auxRaw
    auxTilde := auxTilde }

theorem eq_predictIterOfStages_of_isLEQRKDGPCPredictSweep
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    {T : ButcherTableau s} {G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {τ : ℝ}
    {H : ℝ → ℝ} {hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ}
    {u_n U_nh : Vh} {uPrev auxPrev : Fin s → Vh}
    {iter : LEQRKDGPCPredictIter Vh s}
    (hiter : IsLEQRKDGPCPredictSweep T G τ H hH_of_mem u_n U_nh uPrev auxPrev iter) :
    iter = predictIterOfStages T G τ H hH_of_mem u_n U_nh iter.ξ := by
  obtain ⟨_, hq, hu, hl, hUr, hUt⟩ := hiter
  have hut : iter.uTilde =
      (predictIterOfStages T G τ H hH_of_mem u_n U_nh iter.ξ).uTilde := funext hu
  have hqt : iter.qTilde =
      (predictIterOfStages T G τ H hH_of_mem u_n U_nh iter.ξ).qTilde := by
    ext1 i
    exact (eq_dgDiscreteOp_iff G).mpr (fun ψ ↦ by rw [hq i ψ, hu i])
  have hlt : iter.l = (predictIterOfStages T G τ H hH_of_mem u_n U_nh iter.ξ).l := by
    ext1 i
    rw [hl i]
    have hcongr : ∀ {a b : Vh}, a = b →
        lpSmulTop (hH_of_mem a) (iter.ξ i : Lp ℝ 2 μ) =
          lpSmulTop (hH_of_mem b) (iter.ξ i : Lp ℝ 2 μ) := by
      rintro a _ rfl; rfl
    rw [hcongr (hu i)]
    rfl
  have hUrt : iter.auxRaw =
      (predictIterOfStages T G τ H hH_of_mem u_n U_nh iter.ξ).auxRaw := by
    ext1 i; rw [hUr i, hlt]; rfl
  have hUtt : iter.auxTilde =
      (predictIterOfStages T G τ H hH_of_mem u_n U_nh iter.ξ).auxTilde := by
    ext1 i; rw [hUt i, hUrt]; rfl
  rcases iter with ⟨ξ', qt', ut', l', Ur', Ut'⟩
  dsimp only at hut hqt hlt hUrt hUtt
  subst hut hqt hlt hUrt hUtt
  rfl

/-- Unique solvability of each LEQRK-DG-PC prediction sweep for any algebraically stable
tableau with strictly positive weights $b_i > 0$, symmetric bilinear form `G`, and `τ > 0`. -/
theorem existsUnique_isLEQRKDGPCPredictSweep
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (uPrev auxPrev : Fin s → Vh) :
    ∃! iter : LEQRKDGPCPredictIter Vh s,
      IsLEQRKDGPCPredictSweep T G τ H hH_of_mem u_n U_nh uPrev auxPrev iter := by
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  let P : Lp ℝ 2 μ →L[ℝ] Vh := Vh.orthogonalProjectionOnto
  let L : Vh →ₗ[ℝ] Vh := dgDiscreteOp G
  have hproj_inner : ∀ (u : Lp ℝ 2 μ) (φ : Vh),
      ⟪(P u : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ = ⟪u, (φ : Lp ℝ 2 μ)⟫_ℝ := fun u φ ↦ by
    have hp : ⟪u - Vh.starProjection u, (φ : Lp ℝ 2 μ)⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero u _ φ.2
    rw [inner_sub_left, sub_eq_zero] at hp
    simpa [P] using hp.symm
  let F : (Fin s → Vh) → (Fin s → Vh) := fun ξ i ↦
    ξ i + τ • ∑ j : Fin s, T.matrix i j • L (L (ξ j))
  let rhs : Fin s → Vh := fun i ↦
    -(L (L u_n) + P (lpSmulTop (hH_of_mem (uPrev i)) (auxPrev i : Lp ℝ 2 μ)))
  have hF_bij : Function.Bijective F :=
    bijective_zeroHStageOp T hT hb G hG_symm hτ
  have hiff : ∀ ξ : Fin s → Vh,
      IsLEQRKDGPCPredictSweep T G τ H hH_of_mem u_n U_nh uPrev auxPrev
        (predictIterOfStages T G τ H hH_of_mem u_n U_nh ξ) ↔ F ξ = rhs := fun ξ ↦ by
    have hpt : ∀ i : Fin s,
        (∀ φ : Vh,
          ⟪(ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
            -G (L (u_n + τ • ∑ j : Fin s, T.matrix i j • ξ j)) φ -
              ⟪lpSmulTop (hH_of_mem (uPrev i)) (auxPrev i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ) ↔
        F ξ i = rhs i := fun i ↦ by
      have heq_inner : ∀ φ : Vh,
          ⟪(F ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ - ⟪(rhs i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
            ⟪(ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ +
              G (L (u_n + τ • ∑ j : Fin s, T.matrix i j • ξ j)) φ +
              ⟪lpSmulTop (hH_of_mem (uPrev i)) (auxPrev i : Lp ℝ 2 μ),
                (φ : Lp ℝ 2 μ)⟫_ℝ := fun φ ↦ by
        dsimp only [F, rhs]
        rw [map_add, map_smul, map_sum, map_add, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
        simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [Submodule.coe_add, SetLike.val_smul, Submodule.coe_sum, Submodule.coe_neg,
          Submodule.coe_add, inner_add_left, real_inner_smul_left, sum_inner, inner_neg_left,
          inner_add_left, hproj_inner]
        have hL_left : ∀ w : Vh,
            ⟪(L w : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ = G w φ :=
          fun w ↦ inner_dgDiscreteOp_left G w φ
        have hs : ∑ j : Fin s, ⟪((T.matrix i j • L (L (ξ j)) : Vh) : Lp ℝ 2 μ),
            (φ : Lp ℝ 2 μ)⟫_ℝ =
            ∑ j : Fin s, T.matrix i j * G (L (ξ j)) φ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [SetLike.val_smul, real_inner_smul_left, hL_left]
        have hLu : ⟪(L (L u_n) : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ = G (L u_n) φ := hL_left (L u_n)
        rw [hs, hLu, Finset.mul_sum]
        ring
      constructor
      · intro hφ
        apply ext_inner_right ℝ
        intro φ
        change ⟪(F ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
          ⟪(rhs i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ
        have h0 := heq_inner φ
        linarith [hφ φ]
      · intro heq φ
        have h0 := heq_inner φ
        have hc : ⟪(F ξ i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ =
            ⟪(rhs i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ := by rw [heq]
        linarith
    constructor
    · intro hsw
      funext i
      exact (hpt i).mp (hsw.1 i)
    · intro heq
      refine ⟨fun i ↦ (hpt i).mpr (congrFun heq i), fun i ψ ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      dsimp only [predictIterOfStages]
      rw [inner_dgDiscreteOp_left]
  obtain ⟨ξ, hξ, hξ_uniq⟩ := hF_bij.existsUnique rhs
  refine ⟨predictIterOfStages T G τ H hH_of_mem u_n U_nh ξ, (hiff ξ).mpr hξ, ?_⟩
  intro iter hiter
  have hdata := eq_predictIterOfStages_of_isLEQRKDGPCPredictSweep hiter
  have hξ' := (hiff iter.ξ).mp (hdata ▸ hiter)
  rw [hdata, hξ_uniq iter.ξ hξ']

/-- Canonical unique prediction sweep solver `(uPrev, auxPrev) ↦ LEQRKDGPCPredictIter`. -/
def leqrkDGPCPredictSweep {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (uPrev auxPrev : Fin s → Vh) : LEQRKDGPCPredictIter Vh s :=
  (existsUnique_isLEQRKDGPCPredictSweep T hT hb G hG_symm hτ H hH_of_mem u_n U_nh
    uPrev auxPrev).choose

theorem isLEQRKDGPCPredictSweep_leqrkDGPCPredictSweep
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (uPrev auxPrev : Fin s → Vh) :
    IsLEQRKDGPCPredictSweep T G τ H hH_of_mem u_n U_nh uPrev auxPrev
      (leqrkDGPCPredictSweep T hT hb G hG_symm hτ H hH_of_mem u_n U_nh uPrev auxPrev) :=
  (existsUnique_isLEQRKDGPCPredictSweep T hT hb G hG_symm hτ H hH_of_mem u_n U_nh
    uPrev auxPrev).choose_spec.1

end PredictionSweep

/-! ### 3. Prediction Loop with Early Stopping and Full Scheme 3.2 (LEQRK-DG-PC) -/

section Scheme32

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Iterative prediction loop of up to `L` sweeps starting from `(u₀, U₀)` with tolerance `tol`:
each step `m` solves `leqrkDGPCPredictSweep` and terminates early with
`u_{ih}^{n,*} = \tilde{u}_{ih}^{m+1}` as soon as
`stageLInfDiffENorm ... < ENNReal.ofReal tol`; otherwise after `L` sweeps it returns `u_L`.
At `L = 0`, it returns `u₀` directly. -/
def leqrkDGPCPredictLoop {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (tol : ℝ) : ℕ → (Fin s → Vh) → (Fin s → Vh) → Fin s → Vh
  | 0, uCur, _ => uCur
  | L + 1, uCur, auxCur =>
    let sweep := leqrkDGPCPredictSweep T hT hb G hG_symm hτ H hH_of_mem u_n U_nh uCur auxCur
    if stageLInfDiffENorm (fun i ↦ (sweep.uTilde i : Lp ℝ 2 μ))
        (fun i ↦ (uCur i : Lp ℝ 2 μ)) < ENNReal.ofReal tol then
      sweep.uTilde
    else
      leqrkDGPCPredictLoop T hT hb G hG_symm hτ H hH_of_mem u_n U_nh tol L
        sweep.uTilde sweep.auxTilde

@[simp, grind =]
theorem leqrkDGPCPredictLoop_zero {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (tol : ℝ) (u₀ U₀ : Fin s → Vh) :
    leqrkDGPCPredictLoop T hT hb G hG_symm hτ H hH_of_mem u_n U_nh tol 0 u₀ U₀ = u₀ := rfl

theorem leqrkDGPCPredictLoop_succ {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (tol : ℝ) (L : ℕ) (uCur auxCur : Fin s → Vh) :
    leqrkDGPCPredictLoop T hT hb G hG_symm hτ H hH_of_mem u_n U_nh tol (L + 1) uCur auxCur =
      let sweep := leqrkDGPCPredictSweep T hT hb G hG_symm hτ H hH_of_mem u_n U_nh uCur auxCur
      if stageLInfDiffENorm (fun i ↦ (sweep.uTilde i : Lp ℝ 2 μ))
          (fun i ↦ (uCur i : Lp ℝ 2 μ)) < ENNReal.ofReal tol then
        sweep.uTilde
      else
        leqrkDGPCPredictLoop T hT hb G hG_symm hτ H hH_of_mem u_n U_nh tol L
          sweep.uTilde sweep.auxTilde := rfl

/-- Relational specification of the iterative prediction loop of up to `L` sweeps starting from
`(uCur, auxCur)` with tolerance `tol`:
* at `L = 0`, returns `uCur` immediately (`zero`);
* at `L + 1`, for any sweep `sweep` satisfying `IsLEQRKDGPCPredictSweep`, either the stopping
  criterion `stageLInfDiffENorm ... < ENNReal.ofReal tol` holds and the loop terminates early with
  `sweep.uTilde` (`stop`), or it does not hold and the loop continues for up to `L` further sweeps
  from `(sweep.uTilde, sweep.auxTilde)` (`step`). -/
inductive IsLEQRKDGPCPredictResult {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (tol : ℝ) : ℕ → (Fin s → Vh) → (Fin s → Vh) → (Fin s → Vh) → Prop
  | zero (uCur auxCur : Fin s → Vh) :
      IsLEQRKDGPCPredictResult T G τ H hH_of_mem u_n U_nh tol 0 uCur auxCur uCur
  | stop {L : ℕ} {uCur auxCur : Fin s → Vh} {sweep : LEQRKDGPCPredictIter Vh s}
      (hsweep : IsLEQRKDGPCPredictSweep T G τ H hH_of_mem u_n U_nh uCur auxCur sweep)
      (hstop : stageLInfDiffENorm (fun i ↦ (sweep.uTilde i : Lp ℝ 2 μ))
        (fun i ↦ (uCur i : Lp ℝ 2 μ)) < ENNReal.ofReal tol) :
      IsLEQRKDGPCPredictResult T G τ H hH_of_mem u_n U_nh tol (L + 1) uCur auxCur sweep.uTilde
  | step {L : ℕ} {uCur auxCur uOut : Fin s → Vh} {sweep : LEQRKDGPCPredictIter Vh s}
      (hsweep : IsLEQRKDGPCPredictSweep T G τ H hH_of_mem u_n U_nh uCur auxCur sweep)
      (hcont : ¬ stageLInfDiffENorm (fun i ↦ (sweep.uTilde i : Lp ℝ 2 μ))
        (fun i ↦ (uCur i : Lp ℝ 2 μ)) < ENNReal.ofReal tol)
      (hrest : IsLEQRKDGPCPredictResult T G τ H hH_of_mem u_n U_nh tol L
        sweep.uTilde sweep.auxTilde uOut) :
      IsLEQRKDGPCPredictResult T G τ H hH_of_mem u_n U_nh tol (L + 1) uCur auxCur uOut

@[simp, grind =]
theorem isLEQRKDGPCPredictResult_zero_iff
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (tol : ℝ) (u₀ U₀ uStar : Fin s → Vh) :
    IsLEQRKDGPCPredictResult T G τ H hH_of_mem u_n U_nh tol 0 u₀ U₀ uStar ↔ uStar = u₀ := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .zero _ _

theorem isLEQRKDGPCPredictResult_leqrkDGPCPredictLoop
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (tol : ℝ) (L : ℕ) (u₀ U₀ : Fin s → Vh) :
    IsLEQRKDGPCPredictResult T G τ H hH_of_mem u_n U_nh tol L u₀ U₀
      (leqrkDGPCPredictLoop T hT hb G hG_symm hτ H hH_of_mem u_n U_nh tol L u₀ U₀) := by
  induction L generalizing u₀ U₀ with
  | zero => exact .zero u₀ U₀
  | succ L ih =>
    rw [leqrkDGPCPredictLoop_succ]
    dsimp only
    have hsw := isLEQRKDGPCPredictSweep_leqrkDGPCPredictSweep T hT hb G hG_symm hτ H hH_of_mem
      u_n U_nh u₀ U₀
    split_ifs with hstop
    · exact .stop hsw hstop
    · exact .step hsw hstop (ih _ _)

theorem eq_leqrkDGPCPredictLoop_of_isLEQRKDGPCPredictResult
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    {u_n U_nh : Vh} {tol : ℝ} {L : ℕ} {u₀ U₀ uStar : Fin s → Vh}
    (hres : IsLEQRKDGPCPredictResult T G τ H hH_of_mem u_n U_nh tol L u₀ U₀ uStar) :
    uStar = leqrkDGPCPredictLoop T hT hb G hG_symm hτ H hH_of_mem u_n U_nh tol L u₀ U₀ := by
  induction hres with
  | zero _ _ => rfl
  | @stop _ uCur auxCur sweep hsweep hstop =>
    have hsw_eq : sweep =
        leqrkDGPCPredictSweep T hT hb G hG_symm hτ H hH_of_mem u_n U_nh uCur auxCur :=
      (existsUnique_isLEQRKDGPCPredictSweep T hT hb G hG_symm hτ H hH_of_mem
        u_n U_nh uCur auxCur).choose_spec.2 sweep hsweep
    rw [leqrkDGPCPredictLoop_succ]
    dsimp only
    rw [← hsw_eq, ite_eq_left_iff.mpr fun hn ↦ absurd hstop hn]
  | @step _ uCur auxCur uOut sweep hsweep hcont _ ih =>
    have hsw_eq : sweep =
        leqrkDGPCPredictSweep T hT hb G hG_symm hτ H hH_of_mem u_n U_nh uCur auxCur :=
      (existsUnique_isLEQRKDGPCPredictSweep T hT hb G hG_symm hτ H hH_of_mem
        u_n U_nh uCur auxCur).choose_spec.2 sweep hsweep
    rw [leqrkDGPCPredictLoop_succ]
    dsimp only
    rw [← hsw_eq, ite_eq_right_iff.mpr fun hs ↦ absurd hs hcont]
    exact ih

theorem isLEQRKDGPCPredictResult_iff_eq_loop
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) (tol : ℝ) (L : ℕ) (u₀ U₀ uStar : Fin s → Vh) :
    IsLEQRKDGPCPredictResult T G τ H hH_of_mem u_n U_nh tol L u₀ U₀ uStar ↔
      uStar = leqrkDGPCPredictLoop T hT hb G hG_symm hτ H hH_of_mem u_n U_nh tol L u₀ U₀ :=
  ⟨eq_leqrkDGPCPredictLoop_of_isLEQRKDGPCPredictResult T hT hb G hG_symm hτ H hH_of_mem,
   fun h ↦ h ▸ isLEQRKDGPCPredictResult_leqrkDGPCPredictLoop T hT hb G hG_symm hτ H hH_of_mem
     u_n U_nh tol L u₀ U₀⟩

/-- Full iterate of one LEQRK-DG-PC predictor-corrector step:
the predicted stage states `uStar`, the corrected `LEQRKDGStageStep`, and the projected
auxiliary stage variables $\tilde{U}_{ih} = \Pi \tilde{U}_i$ carried forward to the next step. -/
@[ext]
structure LEQRKDGPCStepIterate (Vh : Submodule ℝ (Lp ℝ 2 μ)) (s : ℕ) where
  /-- Predicted stage states $u_{ih}^{n,*} \in V_h$ produced by the prediction loop. -/
  uStar : Fin s → Vh
  /-- Corrected LEQRK-DG step iterate $(u_h^{n+1}, q_h^{n+1}, U^{n+1}, U_h^{n+1}, \dots)$. -/
  corr : LEQRKDGStageStep Vh s
  /-- Projected auxiliary stages $\tilde{U}_{ih} = \Pi \tilde{U}_i \in V_h$ stored for the next
  step's Lagrange extrapolation. -/
  auxStageProj : Fin s → Vh

/-- Predicate characterizing a solution `step : LEQRKDGPCStepIterate Vh s` of the LEQRK-DG-PC
predictor-corrector step with `L` maximum prediction sweeps and stopping tolerance `tol`. -/
def IsLEQRKDGPCStep {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (L : ℕ) (tol : ℝ) (u_n U_nh : Vh) (u₀ U₀ : Fin s → Vh)
    (step : LEQRKDGPCStepIterate Vh s) : Prop :=
  let : Vh.HasOrthogonalProjection :=
    let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
    inferInstance
  IsLEQRKDGPCPredictResult T G τ H hH_of_mem u_n U_nh tol L u₀ U₀ step.uStar ∧
    IsLEQRKDGStep T G τ (fun i ↦ hH_of_mem (step.uStar i)) u_n U_nh step.corr ∧
    (∀ i : Fin s, step.auxStageProj i = Vh.orthogonalProjectionOnto (step.corr.auxTilde i))

/-- Unique solvability of the LEQRK-DG-PC predictor-corrector step for any algebraically stable
tableau with $b_i > 0$, symmetric bilinear form `G`, and $\tau > 0$. -/
theorem existsUnique_isLEQRKDGPCStep {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    {s : ℕ} (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (L : ℕ) (tol : ℝ) (u_n U_nh : Vh) (u₀ U₀ : Fin s → Vh) :
    ∃! step : LEQRKDGPCStepIterate Vh s,
      IsLEQRKDGPCStep T G τ H hH_of_mem L tol u_n U_nh u₀ U₀ step := by
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  let uStar := leqrkDGPCPredictLoop T hT hb G hG_symm hτ H hH_of_mem u_n U_nh tol L u₀ U₀
  let corr := leqrkDGStep T hT hb G hG_symm hτ (fun i ↦ hH_of_mem (uStar i)) u_n U_nh
  let auxProj : Fin s → Vh := fun i ↦ Vh.orthogonalProjectionOnto (corr.auxTilde i)
  refine ⟨⟨uStar, corr, auxProj⟩,
    ⟨isLEQRKDGPCPredictResult_leqrkDGPCPredictLoop T hT hb G hG_symm hτ H hH_of_mem
      u_n U_nh tol L u₀ U₀,
     isLEQRKDGStep_leqrkDGStep T hT hb G hG_symm hτ _ u_n U_nh, fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨us', c', Up'⟩ ⟨hus', hc', hUp'⟩
  dsimp only at hus' hc' hUp'
  have hus_eq : us' = uStar :=
    eq_leqrkDGPCPredictLoop_of_isLEQRKDGPCPredictResult T hT hb G hG_symm hτ H hH_of_mem hus'
  subst hus_eq
  have hc_eq : c' = corr :=
    eq_leqrkDGStep_of_isLEQRKDGStep T hT hb G hG_symm hτ (fun i ↦ hH_of_mem (uStar i)) hc'
  subst hc_eq
  have hUp_eq : Up' = auxProj := funext hUp'
  subst hUp_eq
  rfl

/-- Concrete specialization of unique solvability of the LEQRK-DG-PC step on
`dgSubmodule hmesh k` with `dgBilinearForm hmesh k a θ bdryPartner` and `ieqAuxFactor Phi C₀`. -/
theorem existsUnique_isLEQRKDGPCStep_dgSubmodule
    {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (a θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    {Phi : ℝ → ℝ} {C₀ : ℝ} (hPhi : ContDiff ℝ 1 Phi) (hpos : ∀ w : ℝ, 0 < Phi w + C₀)
    {s : ℕ} (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i) {τ : ℝ} (hτ : 0 < τ)
    (L : ℕ) (tol : ℝ) (u_n U_nh : dgSubmodule hmesh k)
    (u₀ U₀ : Fin s → dgSubmodule hmesh k) :
    ∃! step : LEQRKDGPCStepIterate (dgSubmodule hmesh k) s,
      IsLEQRKDGPCStep T (dgBilinearForm hmesh k a θ bdryPartner) τ
        (ieqAuxFactor Phi C₀)
        (fun v ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh k hPhi hpos v)
        L tol u_n U_nh u₀ U₀ step :=
  existsUnique_isLEQRKDGPCStep T hT hb (dgBilinearForm hmesh k a θ bdryPartner)
    (dgBilinearForm_symm hmesh k a θ bdryPartner) hτ
    (ieqAuxFactor Phi C₀)
    (fun v ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh k hPhi hpos v)
    L tol u_n U_nh u₀ U₀

/-- Canonical unique LEQRK-DG-PC step solver. -/
def leqrkDGPCStep {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (L : ℕ) (tol : ℝ) (u_n U_nh : Vh) (u₀ U₀ : Fin s → Vh) : LEQRKDGPCStepIterate Vh s :=
  (existsUnique_isLEQRKDGPCStep T hT hb G hG_symm hτ H hH_of_mem L tol u_n U_nh u₀ U₀).choose

theorem isLEQRKDGPCStep_leqrkDGPCStep {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    {s : ℕ} (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (L : ℕ) (tol : ℝ) (u_n U_nh : Vh) (u₀ U₀ : Fin s → Vh) :
    IsLEQRKDGPCStep T G τ H hH_of_mem L tol u_n U_nh u₀ U₀
      (leqrkDGPCStep T hT hb G hG_symm hτ H hH_of_mem L tol u_n U_nh u₀ U₀) :=
  (existsUnique_isLEQRKDGPCStep T hT hb G hG_symm hτ H hH_of_mem L tol u_n U_nh u₀ U₀).choose_spec.1

/-- **Unconditional discrete energy stability of the LEQRK-DG-PC scheme**: any LEQRK-DG-PC step with
an algebraically stable tableau, symmetric bilinear form `G`, and `0 ≤ τ` satisfies
$E_h^{n+1} \le E_h^n - \tau \sum_{i=1}^s b_i \|\xi_{ih}\|_{L^2}^2 \le E_h^n$. -/
theorem discreteEnergy_le_of_isLEQRKDGPCStep
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    {T : ButcherTableau s} (hT : T.IsAlgebraicallyStable)
    {G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 ≤ τ)
    {H : ℝ → ℝ} {hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ}
    {L : ℕ} {tol : ℝ} {u_n q_n U_nh : Vh} (hq_n : q_n = dgDiscreteOp G u_n)
    {u₀ U₀ : Fin s → Vh} {step : LEQRKDGPCStepIterate Vh s}
    (hstep : IsLEQRKDGPCStep T G τ H hH_of_mem L tol u_n U_nh u₀ U₀ step) :
    discreteEnergy step.corr.qNext step.corr.auxNext ≤
        discreteEnergy q_n U_nh -
          τ * ∑ i : Fin s, T.weights i * ‖(step.corr.ξ i : Lp ℝ 2 μ)‖ ^ 2 ∧
      discreteEnergy step.corr.qNext step.corr.auxNext ≤ discreteEnergy q_n U_nh :=
  discreteEnergy_le_of_isLEQRKDGStep hT G hG_symm hτ hq_n hstep.2.1

/-- Concrete specialization of unconditional discrete energy stability of the LEQRK-DG-PC scheme
to `dgSubmodule hmesh k` and `dgBilinearForm hmesh k a θ bdryPartner` with `ieqAuxFactor Phi C₀`:
bilinear symmetry and $L^\infty(\Omega)$ regularity of `H(v)` are discharged automatically. -/
theorem discreteEnergy_le_of_isLEQRKDGPCStep_dgSubmodule
    {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (a θ : ℝ)
    (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
    {Phi : ℝ → ℝ} {C₀ : ℝ} (hPhi : ContDiff ℝ 1 Phi) (hpos : ∀ w : ℝ, 0 < Phi w + C₀)
    {s : ℕ} {T : ButcherTableau s} (hT : T.IsAlgebraicallyStable)
    {τ : ℝ} (hτ : 0 ≤ τ) {L : ℕ} {tol : ℝ}
    {u_n q_n U_nh : dgSubmodule hmesh k}
    (hq_n : q_n = meshDiscreteOp hmesh k a θ bdryPartner u_n)
    {u₀ U₀ : Fin s → dgSubmodule hmesh k}
    {step : LEQRKDGPCStepIterate (dgSubmodule hmesh k) s}
    (hstep : IsLEQRKDGPCStep T (dgBilinearForm hmesh k a θ bdryPartner) τ
      (ieqAuxFactor Phi C₀)
      (fun v ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh k hPhi hpos v)
      L tol u_n U_nh u₀ U₀ step) :
    discreteEnergy step.corr.qNext step.corr.auxNext ≤
        discreteEnergy q_n U_nh -
          τ * ∑ i : Fin s, T.weights i * ‖(step.corr.ξ i : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2 ∧
      discreteEnergy step.corr.qNext step.corr.auxNext ≤ discreteEnergy q_n U_nh :=
  discreteEnergy_le_of_isLEQRKDGPCStep hT (dgBilinearForm_symm hmesh k a θ bdryPartner)
    hτ hq_n hstep

/-- **Zero-iteration reduction ($L = 0$)**: when $L = 0$, the LEQRK-DG-PC scheme skips the
prediction loop and reduces unconditionally to the baseline LEQRK-DG scheme with `uStar = u₀`
(`corr = leqrkDGStep ... u₀`). -/
theorem isLEQRKDGPCStep_zero_iff
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (τ : ℝ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (tol : ℝ) (u_n U_nh : Vh) (u₀ U₀ : Fin s → Vh)
    (step : LEQRKDGPCStepIterate Vh s) :
    let : Vh.HasOrthogonalProjection :=
      let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
      inferInstance
    IsLEQRKDGPCStep T G τ H hH_of_mem 0 tol u_n U_nh u₀ U₀ step ↔
      step.uStar = u₀ ∧
      IsLEQRKDGStep T G τ (fun i ↦ hH_of_mem (u₀ i)) u_n U_nh step.corr ∧
      (∀ i : Fin s, step.auxStageProj i = Vh.orthogonalProjectionOnto (step.corr.auxTilde i)) := by
  let : Vh.HasOrthogonalProjection :=
    let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
    inferInstance
  have hcongr : ∀ {a b : Fin s → Vh}, a = b →
      (IsLEQRKDGStep T G τ (fun i ↦ hH_of_mem (a i)) u_n U_nh step.corr ↔
        IsLEQRKDGStep T G τ (fun i ↦ hH_of_mem (b i)) u_n U_nh step.corr) := by
    rintro a _ rfl; exact Iff.rfl
  constructor
  · rintro ⟨hu, hc, hp⟩
    rw [isLEQRKDGPCPredictResult_zero_iff] at hu
    exact ⟨hu, (hcongr hu).mp hc, hp⟩
  · rintro ⟨hu, hc, hp⟩
    refine ⟨?_, (hcongr hu.symm).mp hc, hp⟩
    rw [isLEQRKDGPCPredictResult_zero_iff]; exact hu

theorem leqrkDGPCStep_zero_corr_eq
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (tol : ℝ) (u_n U_nh : Vh) (u₀ U₀ : Fin s → Vh) :
    (leqrkDGPCStep T hT hb G hG_symm hτ H hH_of_mem 0 tol u_n U_nh u₀ U₀).corr =
      leqrkDGStep T hT hb G hG_symm hτ (fun i ↦ hH_of_mem (u₀ i)) u_n U_nh := by
  have hstep := isLEQRKDGPCStep_leqrkDGPCStep T hT hb G hG_symm hτ H hH_of_mem 0 tol u_n U_nh u₀ U₀
  have h0 := (isLEQRKDGPCStep_zero_iff T G τ H hH_of_mem tol u_n U_nh u₀ U₀ _).mp hstep
  exact eq_leqrkDGStep_of_isLEQRKDGStep T hT hb G hG_symm hτ (fun i ↦ hH_of_mem (u₀ i)) h0.2.1

end Scheme32

/-! ### 4. Full Multi-Step Time Evolution and Global Energy Monotonicity -/

section MultiStepEvolution

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- History record carried from step `n` to step `n + 1` in the full LEQRK-DG-PC time-stepping
algorithm: step index `stepIdx`, previous states `(uPrev, auxPrev)`, stage values `(uStage,
auxStage)` at `t_{n-1} + c_i τ`, and current states `(uCurr, qCurr, auxCurr)` at `t_n`. -/
@[ext]
structure LEQRKDGPCHistory (Vh : Submodule ℝ (Lp ℝ 2 μ)) (s : ℕ) where
  /-- Current completed step index `n`. -/
  stepIdx : ℕ
  /-- Previous solution $u_h^{n-1} \in V_h$ (equals $u_h^0$ at $n = 0$). -/
  uPrev : Vh
  /-- Previous auxiliary variable $U_h^{n-1} \in V_h$ (equals $U_h^0$ at $n = 0$). -/
  auxPrev : Vh
  /-- Stage DG solutions $\tilde{u}_{ih} \in V_h$ from step $n - 1 \to n$. -/
  uStage : Fin s → Vh
  /-- Projected auxiliary stages $\tilde{U}_{ih} \in V_h$ from step $n - 1 \to n$. -/
  auxStage : Fin s → Vh
  /-- Current DG solution $u_h^n \in V_h$. -/
  uCurr : Vh
  /-- Current discrete chemical potential $q_h^n = L_h u_h^n \in V_h$. -/
  qCurr : Vh
  /-- Current auxiliary variable $U_h^n \in V_h$. -/
  auxCurr : Vh

/-- Initial history at $n = 0$: $u_h^0 = \Pi u_0$, $q_h^0 = L_h u_h^0$, $U_h^0 = \Pi U_0$, and
constant history stages $\tilde{u}_{ih} = u_h^0$, $\tilde{U}_{ih} = U_h^0$. -/
def leqrkDGPCEvolveInit {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (u₀ U₀ : Lp ℝ 2 μ) : LEQRKDGPCHistory Vh s :=
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  let uh₀ := Vh.orthogonalProjectionOnto u₀
  let qh₀ := dgDiscreteOp G uh₀
  let Uh₀ := Vh.orthogonalProjectionOnto U₀
  { stepIdx := 0
    uPrev := uh₀
    auxPrev := Uh₀
    uStage := prepareStageExtrapZero uh₀
    auxStage := prepareStageExtrapZero Uh₀
    uCurr := uh₀
    qCurr := qh₀
    auxCurr := Uh₀ }

/-- One full LEQRK-DG-PC time advance `st ↦ st'`:
at `st.stepIdx = 0`, starts prediction from constant extrapolation `prepareStageExtrapZero`;
at `st.stepIdx ≥ 1`, starts prediction from `(s + 2)`-point Lagrange history extrapolation
`prepareStageExtrapSucc`. -/
def leqrkDGPCEvolveStep {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (L : ℕ) (tol : ℝ) (st : LEQRKDGPCHistory Vh s) : LEQRKDGPCHistory Vh s :=
  let tPrev : ℝ := ((st.stepIdx : ℝ) - 1) * τ
  let u₀ : Fin s → Vh :=
    if st.stepIdx = 0 then prepareStageExtrapZero st.uCurr
    else prepareStageExtrapSucc tPrev τ T.nodes st.uPrev st.uStage st.uCurr
  let U₀ : Fin s → Vh :=
    if st.stepIdx = 0 then prepareStageExtrapZero st.auxCurr
    else prepareStageExtrapSucc tPrev τ T.nodes st.auxPrev st.auxStage st.auxCurr
  let out := leqrkDGPCStep T hT hb G hG_symm hτ H hH_of_mem L tol st.uCurr st.auxCurr u₀ U₀
  { stepIdx := st.stepIdx + 1
    uPrev := st.uCurr
    auxPrev := st.auxCurr
    uStage := out.corr.uTilde
    auxStage := out.auxStageProj
    uCurr := out.corr.uNext
    qCurr := out.corr.qNext
    auxCurr := out.corr.auxNext }

theorem leqrkDGPCEvolveStep_of_stepIdx_zero {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh]
    {s : ℕ} (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (L : ℕ) (tol : ℝ) (st : LEQRKDGPCHistory Vh s) (hst : st.stepIdx = 0) :
    leqrkDGPCEvolveStep T hT hb G hG_symm hτ H hH_of_mem L tol st =
      let out := leqrkDGPCStep T hT hb G hG_symm hτ H hH_of_mem L tol st.uCurr st.auxCurr
        (prepareStageExtrapZero st.uCurr) (prepareStageExtrapZero st.auxCurr)
      { stepIdx := 1
        uPrev := st.uCurr
        auxPrev := st.auxCurr
        uStage := out.corr.uTilde
        auxStage := out.auxStageProj
        uCurr := out.corr.uNext
        qCurr := out.corr.qNext
        auxCurr := out.corr.auxNext } := by
  dsimp only [leqrkDGPCEvolveStep]
  rw [ite_eq_left hst, ite_eq_left hst, hst]

/-- Multi-step evolution trajectory `n ↦ LEQRKDGPCHistory Vh s` after `n` steps of size `τ > 0`. -/
def leqrkDGPCEvolve {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (L : ℕ) (tol : ℝ) (u₀ U₀ : Lp ℝ 2 μ) : ℕ → LEQRKDGPCHistory Vh s
  | 0 => leqrkDGPCEvolveInit G u₀ U₀
  | n + 1 => leqrkDGPCEvolveStep T hT hb G hG_symm hτ H hH_of_mem L tol
      (leqrkDGPCEvolve T hT hb G hG_symm hτ H hH_of_mem L tol u₀ U₀ n)

theorem leqrkDGPCEvolve_qCurr_eq {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (L : ℕ) (tol : ℝ) (u₀ U₀ : Lp ℝ 2 μ) (n : ℕ) :
    (leqrkDGPCEvolve T hT hb G hG_symm hτ H hH_of_mem L tol u₀ U₀ n).qCurr =
      dgDiscreteOp G (leqrkDGPCEvolve T hT hb G hG_symm hτ H hH_of_mem L tol u₀ U₀ n).uCurr := by
  cases n with
  | zero => rfl
  | succ m =>
    exact (isLEQRKDGPCStep_leqrkDGPCStep T hT hb G hG_symm hτ H hH_of_mem L tol _ _ _ _).2.1.2.1

/-- **Global discrete energy monotonicity**: along the entire LEQRK-DG-PC evolution trajectory
`n ↦ (q_h^n, U_h^n)`, the discrete modified energy $E_h^n = \frac{1}{2}\|q_h^n\|_{L^2}^2 +
\|U_h^n\|_{L^2}^2$ is non-increasing: $E_h^m \le E_h^n$ for all $n \le m$. -/
theorem discreteEnergy_leqrkDGPCEvolve_antitone
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (hH_of_mem : ∀ v : Vh, MemLp (fun x ↦ H ((v : Lp ℝ 2 μ) x)) (∞ : ℝ≥0∞) μ)
    (L : ℕ) (tol : ℝ) (u₀ U₀ : Lp ℝ 2 μ) :
    Antitone (fun n : ℕ ↦
      let st := leqrkDGPCEvolve T hT hb G hG_symm hτ H hH_of_mem L tol u₀ U₀ n
      discreteEnergy st.qCurr st.auxCurr) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  dsimp only [leqrkDGPCEvolve, leqrkDGPCEvolveStep]
  set st := leqrkDGPCEvolve T hT hb G hG_symm hτ H hH_of_mem L tol u₀ U₀ n
  set u₀_n : Fin s → Vh :=
    if st.stepIdx = 0 then prepareStageExtrapZero st.uCurr
    else prepareStageExtrapSucc (((st.stepIdx : ℝ) - 1) * τ) τ T.nodes st.uPrev st.uStage
      st.uCurr
  set U₀_n : Fin s → Vh :=
    if st.stepIdx = 0 then prepareStageExtrapZero st.auxCurr
    else prepareStageExtrapSucc (((st.stepIdx : ℝ) - 1) * τ) τ T.nodes st.auxPrev st.auxStage
      st.auxCurr
  have hstep := isLEQRKDGPCStep_leqrkDGPCStep T hT hb G hG_symm hτ H hH_of_mem L tol
    st.uCurr st.auxCurr u₀_n U₀_n
  exact (discreteEnergy_le_of_isLEQRKDGPCStep hT hG_symm hτ.le
    (leqrkDGPCEvolve_qCurr_eq T hT hb G hG_symm hτ H hH_of_mem L tol u₀ U₀ n) hstep).2

end MultiStepEvolution

end Papers.arxiv_2101_00152

end

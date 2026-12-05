module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Prasanna Balaprakash, Sven
   Leyffer, "Modeling Design and Control Problems Involving Neural Network Surrogates",
   arXiv:2111.10489, https://arxiv.org/abs/2111.10489. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10489.EmbeddedStationarity
public import PaperLib.Optimization.Complementarity.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Complementarity Formulation and Strong Stationarity (``)

This module formalizes Section 4.2 of Dominic Yang, Prasanna Balaprakash, and Sven Leyffer,
*Modeling Design and Control Problems Involving Neural Network Surrogates* (`arXiv:2111.10489v1`),
covering:

1. **ReLU complementarity constraints (`\eqref{eq:ReLU-CC}`) and MPCC formulations**:
   `IsReLUCC`, `isReLUCC_iff_eq_relu`, layerwise NCP reformulation
   `layerReLUCC_iff_isNCPSolution`, `IsMPCCFeasible` (`\eqref{eq:OptiMultiMPCC}`),
   `IsMPCCNLPFeasible` (`\eqref{eq:OptiDNN-NLP}`), and feasible-set equivalences
   `isMPCCNLPFeasible_iff_isMPCCFeasible`, `exists_isMPCCFeasible_iff_isEmbeddedFeasible`, and
   `exists_isMPCCNLPFeasible_iff_isEmbeddedFeasible`.
2. **MPCC strong stationarity (``) and gradient factorization
   (``)**:
   `IsMPCCStronglyStationary` (`\eqref{eq:StrongStatMulti}`) and
   `isEmbeddedFactoredStationary_of_isMPCCStronglyStationary`.
3. **Stationarity equivalence (``), counterexamples, and exact repairs**:
   - Forward sufficiency `isEmbeddedClarkeStationary_of_isMPCCStronglyStationary` (arbitrary depth).
   - Depth-`1` counterexample `exists_mpccStrongStationarity_oneLayer_counterexample` (biactive
     output gradient sign failure) and depth-`2` counterexample
     `exists_mpccStrongStationarity_twoLayer_counterexample` (even when `\nabla_y f^* > 0`).
   - Exact characterizations `isMPCCStronglyStationary_oneLayer_iff` and
     `isMPCCStronglyStationary_iff_factored_nonneg` via backward-propagated gradients
     `backwardGrad`.

## Main declarations

* `Papers.arxiv_2111_10489.IsReLUCC`,
  `Papers.arxiv_2111_10489.isReLUCC_iff_eq_relu`,
  `Papers.arxiv_2111_10489.layerReLUCC_iff_isNCPSolution`.
* `Papers.arxiv_2111_10489.IsMPCCFeasible`,
  `Papers.arxiv_2111_10489.IsMPCCNLPFeasible`,
  `Papers.arxiv_2111_10489.evalLayer_eq_of_isMPCCFeasible`,
  `Papers.arxiv_2111_10489.isMPCCNLPFeasible_iff_isMPCCFeasible`,
  `Papers.arxiv_2111_10489.exists_isMPCCFeasible_iff_isEmbeddedFeasible`,
  `Papers.arxiv_2111_10489.exists_isMPCCNLPFeasible_iff_isEmbeddedFeasible`.
* `Papers.arxiv_2111_10489.IsMPCCStronglyStationary`,
  `Papers.arxiv_2111_10489.isEmbeddedFactoredStationary_of_isMPCCStronglyStationary`,
  `Papers.arxiv_2111_10489.isEmbeddedClarkeStationary_of_isMPCCStronglyStationary`.
* `Papers.arxiv_2111_10489.exists_mpccStrongStationarity_oneLayer_counterexample`,
  `Papers.arxiv_2111_10489.exists_mpccStrongStationarity_twoLayer_counterexample`,
  `Papers.arxiv_2111_10489.backwardGrad`,
  `Papers.arxiv_2111_10489.isMPCCStronglyStationary_iff_factored_nonneg`,
  `Papers.arxiv_2111_10489.isMPCCStronglyStationary_oneLayer_iff`,
  `Papers.arxiv_2111_10489.exists_concrete_mpccStrongStationarity_twoLayer_witness`.

## Source correspondence

* Section 4.2 (`formulation.tex`, lines 93–135), `\eqref{eq:ReLU-CC}` and `\eqref{eq:OptiDNN-NLP}`:
  `IsReLUCC`, `isReLUCC_iff_eq_relu`, `layerReLUCC_iff_isNCPSolution`, `IsMPCCNLPFeasible`,
  `isMPCCNLPFeasible_iff_isMPCCFeasible`, `exists_isMPCCNLPFeasible_iff_isEmbeddedFeasible`.
* Section 4.2 (`formulation.tex`, lines 243–288), `\eqref{eq:OptiMultiMPCC}`,
  ``, and ``: `IsMPCCFeasible`,
  `IsMPCCStronglyStationary`, `isEmbeddedFactoredStationary_of_isMPCCStronglyStationary`.
* Section 4.2 (`formulation.tex`, lines 290–301), ``:
  `isEmbeddedClarkeStationary_of_isMPCCStronglyStationary`,
  `exists_mpccStrongStationarity_oneLayer_counterexample`,
  `exists_mpccStrongStationarity_twoLayer_counterexample`,
  `isMPCCStronglyStationary_oneLayer_iff`, `isMPCCStronglyStationary_iff_factored_nonneg`,
  `exists_concrete_mpccStrongStationarity_twoLayer_witness`.

## Formalization notes

See `Papers/arxiv_2111_10489/README.md#formalization-notes` for ``
(converse fails at depth `L = 1` when a biactive output neuron has
`(\nabla_y \mathcal{L}^*)_j < 0`, and at depth `L \ge 2` even when `\nabla_y f^* > 0`).
-/

public section

namespace Papers.arxiv_2111_10489

open Matrix Filter Set VariationalAnalysis
open scoped Topology NNReal InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. ReLU Complementarity Constraints and MPCC Formulations -/

section MPCCFormulations

/-- Scalar ReLU complementarity constraint $0 \le y \perp y \ge a$. -/
def IsReLUCC (a y : ℝ) : Prop :=
  0 ≤ y ∧ a ≤ y ∧ y * (y - a) = 0

/-- Definitional unfolding of `IsReLUCC`. -/
lemma isReLUCC_def (a y : ℝ) : IsReLUCC a y = (0 ≤ y ∧ a ≤ y ∧ y * (y - a) = 0) := by rfl

@[grind =]
lemma isReLUCC_iff (a y : ℝ) : IsReLUCC a y ↔ 0 ≤ y ∧ a ≤ y ∧ y * (y - a) = 0 := by exact Iff.rfl

/-- Exact equivalence `IsReLUCC a y ↔ y = Real.relu a`. -/
theorem isReLUCC_iff_eq_relu (a y : ℝ) : IsReLUCC a y ↔ y = Real.relu a := by
  constructor
  · rintro ⟨hy0, hay, hcomp⟩
    rcases mul_eq_zero.mp hcomp with hy | hya
    · rw [hy] at hay ⊢
      exact (Real.relu_of_nonpos hay).symm
    · have hyeq : y = a := sub_eq_zero.mp hya
      rw [hyeq] at hy0 ⊢
      exact (Real.relu_of_nonneg hy0).symm
  · rintro rfl
    rcases le_total 0 a with ha | ha
    · rw [Real.relu_of_nonneg ha]
      exact ⟨ha, le_rfl, by ring⟩
    · rw [Real.relu_of_nonpos ha]
      exact ⟨le_rfl, ha, by ring⟩

/-- Layerwise equivalence between componentwise `IsReLUCC` and `Complementarity.IsNCPSolution` on
the shifted affine map `v ↦ v - (Wᵀ *ᵥ z + b)`. -/
theorem layerReLUCC_iff_isNCPSolution {N M : ℕ} (W : Matrix (Fin N) (Fin M) ℝ)
    (b : Fin M → ℝ) (z : Fin N → ℝ) (y : Fin M → ℝ) :
    (∀ j : Fin M, IsReLUCC ((Wᵀ *ᵥ z + b) j) (y j)) ↔
      Complementarity.IsNCPSolution (fun v ↦ v - (Wᵀ *ᵥ z + b)) y := by
  rw [Complementarity.isNCPSolution_iff]
  simp only [isReLUCC_iff, Pi.sub_apply, sub_nonneg, forall_and]

/-- Feasible point `(x, y)` of the multi-layer complementarity-constrained ReLU DNN program. -/
def IsMPCCFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (y : (l : Fin (L + 1)) → Fin (width l) → ℝ) : Prop :=
  x ∈ X ∧
    y 0 = x.ofLp ∧
    (∀ k : Fin m, c (x, WithLp.toLp 2 (y (Fin.last L))) k ≤ 0) ∧
    ∀ (l : Fin L) (j : Fin (width l.succ)),
      IsReLUCC (net.layerAffine l (y l.castSucc) j) (y l.succ j)

/-- Definitional unfolding of `IsMPCCFeasible`. -/
lemma isMPCCFeasible_def {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (y : (l : Fin (L + 1)) → Fin (width l) → ℝ) :
    IsMPCCFeasible net c X x y =
      (x ∈ X ∧ y 0 = x.ofLp ∧
        (∀ k : Fin m, c (x, WithLp.toLp 2 (y (Fin.last L))) k ≤ 0) ∧
        ∀ (l : Fin L) (j : Fin (width l.succ)),
          IsReLUCC (net.layerAffine l (y l.castSucc) j) (y l.succ j)) := by rfl

/-- Feasible point `(x, y, s)` of the lifted nonlinear programming complementarity formulation with
nonnegative slacks and aggregated bilinear complementarity inequality. -/
def IsMPCCNLPFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (y : (l : Fin (L + 1)) → Fin (width l) → ℝ)
    (s : (l : Fin L) → Fin (width l.succ) → ℝ) : Prop :=
  x ∈ X ∧
    y 0 = x.ofLp ∧
    (∀ k : Fin m, c (x, WithLp.toLp 2 (y (Fin.last L))) k ≤ 0) ∧
    (∀ (l : Fin L) (j : Fin (width l.succ)),
      y l.succ j - s l j = net.layerAffine l (y l.castSucc) j) ∧
    (∀ (l : Fin L) (j : Fin (width l.succ)), 0 ≤ y l.succ j) ∧
    (∀ (l : Fin L) (j : Fin (width l.succ)), 0 ≤ s l j) ∧
    (∑ l : Fin L, ∑ j : Fin (width l.succ), y l.succ j * s l j) ≤ 0

/-- Definitional unfolding of `IsMPCCNLPFeasible`. -/
lemma isMPCCNLPFeasible_def {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (y : (l : Fin (L + 1)) → Fin (width l) → ℝ)
    (s : (l : Fin L) → Fin (width l.succ) → ℝ) :
    IsMPCCNLPFeasible net c X x y s =
      (x ∈ X ∧ y 0 = x.ofLp ∧
        (∀ k : Fin m, c (x, WithLp.toLp 2 (y (Fin.last L))) k ≤ 0) ∧
        (∀ (l : Fin L) (j : Fin (width l.succ)),
          y l.succ j - s l j = net.layerAffine l (y l.castSucc) j) ∧
        (∀ (l : Fin L) (j : Fin (width l.succ)), 0 ≤ y l.succ j) ∧
        (∀ (l : Fin L) (j : Fin (width l.succ)), 0 ≤ s l j) ∧
        (∑ l : Fin L, ∑ j : Fin (width l.succ), y l.succ j * s l j) ≤ 0) := by rfl

private lemma evalLayer_eq_of_layerReLUCC {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) {x : Fin (width 0) → ℝ}
    {y : (l : Fin (L + 1)) → Fin (width l) → ℝ}
    (hy0 : y 0 = x)
    (hcc : ∀ (l : Fin L) (j : Fin (width l.succ)),
      IsReLUCC (net.layerAffine l (y l.castSucc) j) (y l.succ j)) :
    y = net.evalLayer x := by
  funext i
  induction i using Fin.induction with
  | zero => rw [hy0, FeedforwardNet.evalLayer_zero]
  | succ l ih =>
    ext j
    rw [FeedforwardNet.evalLayer_succ, ← ih]
    exact (isReLUCC_iff_eq_relu _ _).mp (hcc l j)

/-- Any feasible MPCC layer trajectory `y` coincides with the network forward pass
`net.evalLayer x.ofLp`. -/
theorem evalLayer_eq_of_isMPCCFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    {net : FeedforwardNet L width}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin (width 0)))}
    {x : EuclideanSpace ℝ (Fin (width 0))}
    {y : (l : Fin (L + 1)) → Fin (width l) → ℝ}
    (hfeas : IsMPCCFeasible net c X x y) :
    y = net.evalLayer x.ofLp :=
  evalLayer_eq_of_layerReLUCC net hfeas.2.1 hfeas.2.2.2

/-- Exact equivalence between lifted slack-NLP feasibility `IsMPCCNLPFeasible` and `IsMPCCFeasible`
with slack `s^ℓ = y^ℓ - ((W^ℓ)^⊤ y^{ℓ-1} + b^ℓ)`. -/
theorem isMPCCNLPFeasible_iff_isMPCCFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (y : (l : Fin (L + 1)) → Fin (width l) → ℝ)
    (s : (l : Fin L) → Fin (width l.succ) → ℝ) :
    IsMPCCNLPFeasible net c X x y s ↔
      IsMPCCFeasible net c X x y ∧
        ∀ (l : Fin L) (j : Fin (width l.succ)),
          s l j = y l.succ j - net.layerAffine l (y l.castSucc) j := by
  constructor
  · rintro ⟨hx, hy0, hc, haff, hy_nonneg, hs_nonneg, hsum_le⟩
    have hs_eq : ∀ (l : Fin L) (j : Fin (width l.succ)),
        s l j = y l.succ j - net.layerAffine l (y l.castSucc) j := fun l j ↦ by
      linarith [haff l j]
    have hsum_eq : ∑ l : Fin L, ∑ j : Fin (width l.succ), y l.succ j * s l j = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hy_nonneg l j) (hs_nonneg l j))
    have hprod_zero : ∀ (l : Fin L) (j : Fin (width l.succ)), y l.succ j * s l j = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hy_nonneg l j) (hs_nonneg l j))] at hsum_eq
      intro l j
      have hl := hsum_eq l (Finset.mem_univ l)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦
        mul_nonneg (hy_nonneg l j') (hs_nonneg l j'))] at hl
      exact hl j (Finset.mem_univ j)
    refine ⟨⟨hx, hy0, hc, fun l j ↦ ⟨hy_nonneg l j, ?_, ?_⟩⟩, hs_eq⟩
    · have := hs_nonneg l j; rw [hs_eq l j] at this; linarith
    · simpa [hs_eq l j] using hprod_zero l j
  · rintro ⟨⟨hx, hy0, hc, hcc⟩, hs_eq⟩
    refine ⟨hx, hy0, hc, fun l j ↦ ?_, fun l j ↦ (hcc l j).1, fun l j ↦ ?_, ?_⟩
    · rw [hs_eq l j]; ring
    · rw [hs_eq l j]; linarith [(hcc l j).2.1]
    · have hzero : ∑ l : Fin L, ∑ j : Fin (width l.succ), y l.succ j * s l j = 0 :=
        Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [hs_eq l j]; exact (hcc l j).2.2
      exact le_of_eq hzero

/-- Projection of `IsMPCCFeasible` onto embedded feasibility. -/
theorem exists_isMPCCFeasible_iff_isEmbeddedFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    (∃ y, IsMPCCFeasible net c X x y) ↔
      x ∈ X ∧ ∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0 := by
  constructor
  · rintro ⟨y, hy⟩
    have heq := evalLayer_eq_of_isMPCCFeasible hy
    refine ⟨hy.1, fun k ↦ ?_⟩
    have hlast : WithLp.toLp 2 (y (Fin.last L)) = net.evalEuclidean x := by
      ext j; simp [heq, FeedforwardNet.eval_eq_evalLayer_last]
    rw [← hlast]; exact hy.2.2.1 k
  · rintro ⟨hx, hc⟩
    refine ⟨net.evalLayer x.ofLp, hx, FeedforwardNet.evalLayer_zero net x.ofLp, fun k ↦ ?_,
      fun l j ↦ (isReLUCC_iff_eq_relu _ _).mpr (by simp)⟩
    have hlast : WithLp.toLp 2 (net.evalLayer x.ofLp (Fin.last L)) = net.evalEuclidean x := by
      ext j; simp [FeedforwardNet.eval_eq_evalLayer_last]
    rw [hlast]; exact hc k

/-- Projection of `IsMPCCNLPFeasible` onto embedded feasibility. -/
theorem exists_isMPCCNLPFeasible_iff_isEmbeddedFeasible {L m : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last L))) →
      EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin (width 0))))
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    (∃ y s, IsMPCCNLPFeasible net c X x y s) ↔
      x ∈ X ∧ ∀ k : Fin m, c (x, net.evalEuclidean x) k ≤ 0 := by
  rw [← exists_isMPCCFeasible_iff_isEmbeddedFeasible net c X x]
  constructor
  · rintro ⟨y, s, hnlp⟩
    exact ⟨y, ((isMPCCNLPFeasible_iff_isMPCCFeasible net c X x y s).mp hnlp).1⟩
  · rintro ⟨y, hmpcc⟩
    refine ⟨y, fun l j ↦ y l.succ j - net.layerAffine l (y l.castSucc) j, ?_⟩
    exact (isMPCCNLPFeasible_iff_isMPCCFeasible net c X x y _).mpr ⟨hmpcc, fun _ _ ↦ rfl⟩

end MPCCFormulations

/-! ### 2. Strong Stationarity and Gradient Factorization -/

section StrongStationarity

variable {L m : ℕ} {width : Fin (L + 2) → ℕ}

/-- Scheel–Scholtes strong stationarity of `(x0, y)` for the multi-layer complementarity-constrained
ReLU DNN program. -/
def IsMPCCStronglyStationary (net : FeedforwardNet (L + 1) width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last (L + 1)))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last (L + 1)))) →
      EuclideanSpace ℝ (Fin m))
    (x0 : EuclideanSpace ℝ (Fin (width 0)))
    (y : (l : Fin (L + 2)) → Fin (width l) → ℝ) : Prop :=
  (∀ k : Fin m, c (x0, WithLp.toLp 2 (y (Fin.last (L + 1)))) k ≤ 0) ∧
    y 0 = x0.ofLp ∧
    (∀ (l : Fin (L + 1)) (j : Fin (width l.succ)),
      IsReLUCC (net.layerAffine l (y l.castSucc) j) (y l.succ j)) ∧
    ∃ (μ : EuclideanSpace ℝ (Fin m))
      (ν₁ ν₂ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ),
      (∀ k : Fin m, 0 ≤ μ k) ∧
      inner ℝ μ (c (x0, WithLp.toLp 2 (y (Fin.last (L + 1))))) = 0 ∧
      (fun i : Fin (width 0) ↦
        (gradient (fun z ↦ f (z, WithLp.toLp 2 (y (Fin.last (L + 1)))) +
            inner ℝ μ (c (z, WithLp.toLp 2 (y (Fin.last (L + 1)))))) x0).ofLp i +
          (net.weight 0 *ᵥ ν₂ 0) i) = 0 ∧
      (∀ l : Fin L, (fun i : Fin (width l.castSucc.succ) ↦
        -ν₁ l.castSucc i - ν₂ l.castSucc i + (net.weight l.succ *ᵥ ν₂ l.succ) i) = 0) ∧
      (fun j : Fin (width (Fin.last (L + 1))) ↦
        (gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w)))
            (WithLp.toLp 2 (y (Fin.last (L + 1))))).ofLp j -
          ν₁ (Fin.last L) j - ν₂ (Fin.last L) j) = 0 ∧
      (∀ (l : Fin (L + 1)) (j : Fin (width l.succ)), 0 < y l.succ j → ν₁ l j = 0) ∧
      (∀ (l : Fin (L + 1)) (j : Fin (width l.succ)),
        net.layerAffine l (y l.castSucc) j < y l.succ j → ν₂ l j = 0) ∧
      ∀ (l : Fin (L + 1)) (j : Fin (width l.succ)),
        y l.succ j = 0 → net.layerAffine l (y l.castSucc) j = 0 → 0 ≤ ν₁ l j ∧ 0 ≤ ν₂ l j

/-- Definitional unfolding of `IsMPCCStronglyStationary`. -/
lemma isMPCCStronglyStationary_def (net : FeedforwardNet (L + 1) width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last (L + 1)))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last (L + 1)))) →
      EuclideanSpace ℝ (Fin m))
    (x0 : EuclideanSpace ℝ (Fin (width 0)))
    (y : (l : Fin (L + 2)) → Fin (width l) → ℝ) :
    IsMPCCStronglyStationary net f c x0 y =
      ((∀ k : Fin m, c (x0, WithLp.toLp 2 (y (Fin.last (L + 1)))) k ≤ 0) ∧
        y 0 = x0.ofLp ∧
        (∀ (l : Fin (L + 1)) (j : Fin (width l.succ)),
          IsReLUCC (net.layerAffine l (y l.castSucc) j) (y l.succ j)) ∧
        ∃ (μ : EuclideanSpace ℝ (Fin m))
          (ν₁ ν₂ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ),
          (∀ k : Fin m, 0 ≤ μ k) ∧
          inner ℝ μ (c (x0, WithLp.toLp 2 (y (Fin.last (L + 1))))) = 0 ∧
          (fun i : Fin (width 0) ↦
            (gradient (fun z ↦ f (z, WithLp.toLp 2 (y (Fin.last (L + 1)))) +
                inner ℝ μ (c (z, WithLp.toLp 2 (y (Fin.last (L + 1)))))) x0).ofLp i +
              (net.weight 0 *ᵥ ν₂ 0) i) = 0 ∧
          (∀ l : Fin L, (fun i : Fin (width l.castSucc.succ) ↦
            -ν₁ l.castSucc i - ν₂ l.castSucc i + (net.weight l.succ *ᵥ ν₂ l.succ) i) = 0) ∧
          (fun j : Fin (width (Fin.last (L + 1))) ↦
            (gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w)))
                (WithLp.toLp 2 (y (Fin.last (L + 1))))).ofLp j -
              ν₁ (Fin.last L) j - ν₂ (Fin.last L) j) = 0 ∧
          (∀ (l : Fin (L + 1)) (j : Fin (width l.succ)), 0 < y l.succ j → ν₁ l j = 0) ∧
          (∀ (l : Fin (L + 1)) (j : Fin (width l.succ)),
            net.layerAffine l (y l.castSucc) j < y l.succ j → ν₂ l j = 0) ∧
          ∀ (l : Fin (L + 1)) (j : Fin (width l.succ)),
            y l.succ j = 0 → net.layerAffine l (y l.castSucc) j = 0 →
              0 ≤ ν₁ l j ∧ 0 ≤ ν₂ l j) := by rfl

/-- Any strongly stationary state trajectory `y` equals `net.evalLayer x0.ofLp`. -/
theorem evalLayer_eq_of_isMPCCStronglyStationary {net : FeedforwardNet (L + 1) width}
    {f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last (L + 1)))) → ℝ}
    {c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last (L + 1)))) →
      EuclideanSpace ℝ (Fin m)}
    {x0 : EuclideanSpace ℝ (Fin (width 0))}
    {y : (l : Fin (L + 2)) → Fin (width l) → ℝ}
    (hst : IsMPCCStronglyStationary net f c x0 y) :
    y = net.evalLayer x0.ofLp :=
  evalLayer_eq_of_layerReLUCC net hst.2.1 hst.2.2.1

private lemma scaledWeight_mulVec_eq_weight_mulVec_of_step
    (net : FeedforwardNet (L + 1) width)
    (κ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ)
    (g ν₂ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ)
    (hcomp : ∀ (l : Fin (L + 1)) (j : Fin (width l.succ)), κ l j * g l j = ν₂ l j)
    (l : Fin (L + 1)) :
    scaledWeight net κ l *ᵥ g l = net.weight l *ᵥ ν₂ l := by
  ext r
  simp only [Matrix.mulVec, dotProduct, scaledWeight_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, hcomp l j]

private lemma scaledJacobian_mulVec_eq_weight_zero_mulVec
    (net : FeedforwardNet (L + 1) width)
    (κ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ)
    (g ν₂ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ)
    (gFinal : Fin (width (Fin.last (L + 1))) → ℝ)
    (hg_last : g (Fin.last L) = gFinal)
    (hg_cast : ∀ k : Fin L, g k.castSucc = net.weight k.succ *ᵥ ν₂ k.succ)
    (hcomp : ∀ (l : Fin (L + 1)) (j : Fin (width l.succ)), κ l j * g l j = ν₂ l j) :
    scaledJacobian net κ *ᵥ gFinal = net.weight 0 *ᵥ ν₂ 0 := by
  have hstep := scaledWeight_mulVec_eq_weight_mulVec_of_step net κ g ν₂ hcomp
  have hind : ∀ (d : ℕ) (l : Fin (L + 1)), L - l.val = d →
      scaledJacobianPrefix net κ (Fin.last (L + 1)) *ᵥ gFinal =
        scaledJacobianPrefix net κ l.castSucc *ᵥ (net.weight l *ᵥ ν₂ l) := by
    intro d
    induction d with
    | zero =>
      intro l hl
      have hleq : l = Fin.last L := Fin.ext (by have := l.isLt; simp; omega)
      rw [hleq]
      have hstep_last := hstep (Fin.last L)
      rw [hg_last] at hstep_last
      exact (congrArg (· *ᵥ gFinal) (scaledJacobianPrefix_succ net κ (Fin.last L))).trans
        (by rw [← Matrix.mulVec_mulVec, hstep_last])
    | succ d ih =>
      intro l hl
      have hlt : l.val < L := by have := l.isLt; omega
      let k : Fin L := ⟨l.val, hlt⟩
      have hleq : l = k.castSucc := Fin.ext rfl
      rw [hleq]
      have hksucc : L - k.succ.val = d := by simp [k] at hl ⊢; omega
      rw [ih k.succ hksucc]
      change scaledJacobianPrefix net κ k.castSucc.succ *ᵥ (net.weight k.succ *ᵥ ν₂ k.succ) =
        scaledJacobianPrefix net κ k.castSucc.castSucc *ᵥ (net.weight k.castSucc *ᵥ ν₂ k.castSucc)
      rw [← hg_cast k, scaledJacobianPrefix_succ, ← Matrix.mulVec_mulVec, hstep k.castSucc]
  have h0 := hind (L - 0) 0 rfl
  rw [scaledJacobian_def, h0]
  change scaledJacobianPrefix net κ 0 *ᵥ (net.weight 0 *ᵥ ν₂ 0) = net.weight 0 *ᵥ ν₂ 0
  rw [scaledJacobianPrefix_zero, Matrix.one_mulVec]
  rfl

/-- Every MPCC strongly stationary point `(x0, y)` satisfies factored embedded stationarity
`IsEmbeddedFactoredStationary` at arbitrary depth `L + 1`. -/
theorem isEmbeddedFactoredStationary_of_isMPCCStronglyStationary
    (net : FeedforwardNet (L + 1) width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last (L + 1)))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last (L + 1)))) →
      EuclideanSpace ℝ (Fin m))
    (x0 : EuclideanSpace ℝ (Fin (width 0)))
    {y : (l : Fin (L + 2)) → Fin (width l) → ℝ}
    (hst : IsMPCCStronglyStationary net f c x0 y) :
    IsEmbeddedFactoredStationary net f c x0 := by
  have hy_eq : y = net.evalLayer x0.ofLp := evalLayer_eq_of_isMPCCStronglyStationary hst
  have hlast_eq : WithLp.toLp 2 (y (Fin.last (L + 1))) = net.evalEuclidean x0 := by
    ext j; simp [hy_eq, FeedforwardNet.eval_eq_evalLayer_last]
  obtain ⟨hc_le, _, _, μ, ν₁, ν₂, hμ_nonneg, hcomp_c, hKKT1, hKKT2, hKKT3,
    hν₁_pos, hν₂_pos, hbiact⟩ := hst
  rw [hlast_eq] at hc_le hcomp_c hKKT1 hKKT3
  let gFinal : Fin (width (Fin.last (L + 1))) → ℝ :=
    (gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w))) (net.evalEuclidean x0)).ofLp
  let g : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ := fun l ↦
    if h : l = Fin.last L then h ▸ gFinal
    else
      let k : Fin L := ⟨l.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp l.isLt)
        (Fin.val_ne_of_ne h)⟩
      net.weight k.succ *ᵥ ν₂ k.succ
  have hg_last : g (Fin.last L) = gFinal := by simp [g]
  have hg_cast : ∀ k : Fin L, g k.castSucc = net.weight k.succ *ᵥ ν₂ k.succ := by
    intro k
    simp only [g, Fin.castSucc_ne_last k, ↓reduceDIte]
    rfl
  have hg_kkt : ∀ (l : Fin (L + 1)), ν₁ l + ν₂ l = g l := by
    refine Fin.lastCases ?_ ?_
    · rw [hg_last]
      ext j
      have hj := congrFun hKKT3 j
      simp only [Pi.zero_apply] at hj
      simp only [Pi.add_apply, gFinal]
      linarith
    · intro k
      rw [hg_cast k]
      ext j
      have hj := congrFun (hKKT2 k) j
      simp only [Pi.zero_apply] at hj
      simp only [Pi.add_apply]
      linarith
  let κ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ := fun l j ↦
    if net.preAct x0.ofLp l j < 0 then 0
    else if 0 < net.preAct x0.ofLp l j then 1
    else if g l j = 0 then 0 else ν₂ l j / g l j
  have hpre_eq : ∀ l : Fin (L + 1),
      net.layerAffine l (y l.castSucc) = net.preAct x0.ofLp l := fun l ↦ by
    rw [hy_eq]; rfl
  have hy_succ_eq : ∀ (l : Fin (L + 1)) (j : Fin (width l.succ)),
      y l.succ j = Real.relu (net.preAct x0.ofLp l j) := fun l j ↦ by
    rw [hy_eq, FeedforwardNet.evalLayer_succ_eq_relu_preAct]
  have hκ_adm : IsAdmissibleScaling net x0.ofLp κ := by
    refine ⟨fun l j ha ↦ ?_, fun l j hz ↦ ?_, fun l j hi ↦ ?_⟩
    · rw [mem_activeNeurons_iff] at ha
      have hnotlt : ¬ net.preAct x0.ofLp l j < 0 := not_lt.mpr ha.le
      simp only [κ, hnotlt, ha, ↓reduceIte]
    · rw [mem_zeroNeurons_iff] at hz
      have hy0 : y l.succ j = 0 := by rw [hy_succ_eq, hz, Real.relu_of_nonpos le_rfl]
      have haff0 : net.layerAffine l (y l.castSucc) j = 0 := by rw [hpre_eq, hz]
      obtain ⟨h1_nonneg, h2_nonneg⟩ := hbiact l j hy0 haff0
      have hg_eq : ν₁ l j + ν₂ l j = g l j := congrFun (hg_kkt l) j
      have h2_le_g : ν₂ l j ≤ g l j := by linarith
      simp only [κ, hz, lt_irrefl, ↓reduceIte]
      by_cases hg0 : g l j = 0
      · simp [hg0]
      · simp only [hg0, ↓reduceIte]
        have hg_pos : 0 < g l j := lt_of_le_of_ne (le_trans h2_nonneg h2_le_g) (Ne.symm hg0)
        exact ⟨div_nonneg h2_nonneg hg_pos.le, (div_le_one hg_pos).mpr h2_le_g⟩
    · rw [mem_inactiveNeurons_iff] at hi
      simp only [κ, hi, ↓reduceIte]
  have hcomp_κ : ∀ (l : Fin (L + 1)) (j : Fin (width l.succ)), κ l j * g l j = ν₂ l j := by
    intro l j
    rcases lt_trichotomy (net.preAct x0.ofLp l j) 0 with hlt | heq | hgt
    · have hy0 : y l.succ j = 0 := by rw [hy_succ_eq, Real.relu_of_nonpos hlt.le]
      have hlt_aff : net.layerAffine l (y l.castSucc) j < y l.succ j := by
        rw [hpre_eq, hy0]; exact hlt
      have hν₂0 : ν₂ l j = 0 := hν₂_pos l j hlt_aff
      simp only [κ, hlt, ↓reduceIte, zero_mul, hν₂0]
    · have hy0 : y l.succ j = 0 := by rw [hy_succ_eq, heq, Real.relu_of_nonpos le_rfl]
      have haff0 : net.layerAffine l (y l.castSucc) j = 0 := by rw [hpre_eq, heq]
      obtain ⟨h1_nonneg, h2_nonneg⟩ := hbiact l j hy0 haff0
      have hg_eq : ν₁ l j + ν₂ l j = g l j := congrFun (hg_kkt l) j
      simp only [κ, heq, lt_irrefl, ↓reduceIte]
      by_cases hg0 : g l j = 0
      · simp only [hg0, ↓reduceIte, mul_zero]
        linarith
      · simp only [hg0, ↓reduceIte]
        exact div_mul_cancel₀ _ hg0
    · have hnotlt : ¬ net.preAct x0.ofLp l j < 0 := not_lt.mpr hgt.le
      have hy_pos : 0 < y l.succ j := by rw [hy_succ_eq, Real.relu_of_nonneg hgt.le]; exact hgt
      have hν₁0 : ν₁ l j = 0 := hν₁_pos l j hy_pos
      have hg_eq : ν₁ l j + ν₂ l j = g l j := congrFun (hg_kkt l) j
      simp only [κ, hnotlt, hgt, ↓reduceIte, one_mul]
      linarith
  have hjac := scaledJacobian_mulVec_eq_weight_zero_mulVec net κ g ν₂ gFinal hg_last hg_cast hcomp_κ
  refine ⟨hc_le, μ, κ, hμ_nonneg, hcomp_c, hκ_adm, ?_⟩
  apply WithLp.ofLp_injective 2
  ext i
  have hi := congrFun hKKT1 i
  have hjac_i := congrFun hjac i
  dsimp only [gFinal] at hjac_i
  simp only [PiLp.add_apply, PiLp.zero_apply, Pi.zero_apply] at hi ⊢
  linarith

end StrongStationarity

/-! ### 3. Stationarity Equivalence, Counterexamples, and Repairs -/

section EquivStatMulti

/-- Under `ContDiffAt ℝ 1` of `f, c` and `IsZeroNeuronHyperplanesGeneralPosition net x0`, MPCC
strong stationarity implies embedded Clarke stationarity at arbitrary depth `L + 1`. -/
theorem isEmbeddedClarkeStationary_of_isMPCCStronglyStationary {L m : ℕ}
    {width : Fin (L + 2) → ℕ}
    (net : FeedforwardNet (L + 1) width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last (L + 1)))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last (L + 1)))) →
      EuclideanSpace ℝ (Fin m))
    (x0 : EuclideanSpace ℝ (Fin (width 0)))
    (hf : ContDiffAt ℝ 1 f (x0, net.evalEuclidean x0))
    (hc : ContDiffAt ℝ 1 c (x0, net.evalEuclidean x0))
    (hgp : IsZeroNeuronHyperplanesGeneralPosition net x0)
    {y : (l : Fin (L + 2)) → Fin (width l) → ℝ}
    (hst : IsMPCCStronglyStationary net f c x0 y) :
    IsEmbeddedClarkeStationary net f c x0 :=
  isEmbeddedClarkeStationary_of_isEmbeddedFactoredStationary net f c x0 hf hc hgp
    (isEmbeddedFactoredStationary_of_isMPCCStronglyStationary net f c x0 hst)

/-- Depth-`1` counterexample showing that embedded Clarke stationarity does not imply MPCC strong
stationarity: with `W^0 = [[1]]`, `b^0 = [0]`, `x^* = 0`, `f(x, y) = \frac{1}{2} x_0 - y_0`,
`c(x, y) = [-1]`, and `X = \overline{B}(0, 1)`, `SatisfiesGeneralAssumption`, interior feasibility,
and `IsZeroNeuronHyperplanesGeneralPosition` hold, `x^*` is embedded Clarke stationary (with
`\mu = 0, \kappa = 1/2`), yet `(x^*, y^*)` is not MPCC strongly stationary because
`(\nabla_y f^*)_0 = -1 < 0` violates biactive multiplier nonnegativity
`\nu_{1,0} + \nu_{2,0} = (\nabla_y \mathcal{L}^*)_0 \ge 0`. -/
theorem exists_mpccStrongStationarity_oneLayer_counterexample :
    ∃ (width : Fin 2 → ℕ) (net : FeedforwardNet 1 width)
      (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 1))) → ℝ)
      (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 1))) →
        EuclideanSpace ℝ (Fin 1))
      (X : Set (EuclideanSpace ℝ (Fin (width 0))))
      (x : EuclideanSpace ℝ (Fin (width 0))),
      SatisfiesGeneralAssumption f c X ∧
      x ∈ X ∧
      IsZeroNeuronHyperplanesGeneralPosition net x ∧
      IsEmbeddedClarkeStationary net f c x ∧
      ¬ IsMPCCStronglyStationary net f c x (net.evalLayer x.ofLp) := by
  let net : FeedforwardNet 1 (fun _ ↦ 1) :=
    { weight := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ), bias := fun _ ↦ 0 }
  let cx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  let cy : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  let Lf : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (innerSL ℝ cx).comp (ContinuousLinearMap.fst ℝ _ _) +
      (innerSL ℝ cy).comp (ContinuousLinearMap.snd ℝ _ _)
  let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := ⇑Lf
  let c : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ WithLp.toLp 2 ![-1]
  let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let x0 : EuclideanSpace ℝ (Fin 1) := 0
  have hass : SatisfiesGeneralAssumption f c X :=
    ⟨(Lf.contDiff : ContDiff ℝ 2 Lf), Lf.toLinearMap.convexOn convex_univ,
      contDiff_const, fun _ ↦ convexOn_const _ convex_univ,
      convex_closedBall 0 1, isCompact_closedBall 0 1⟩
  have hx_mem : x0 ∈ X := Metric.mem_closedBall_self zero_le_one
  have hpre00 : net.preAct x0.ofLp 0 0 = 0 := by
    simp [net, FeedforwardNet.preAct_apply, x0]
  have heval0 : net.evalEuclidean x0 = 0 := by
    ext j; fin_cases j
    rw [FeedforwardNet.evalEuclidean_apply, FeedforwardNet.eval_eq_evalLayer_last,
      show Fin.last 1 = (0 : Fin 1).succ from rfl, FeedforwardNet.evalLayer_succ_eq_relu_preAct]
    change Real.relu (net.preAct x0.ofLp 0 0) = (0 : EuclideanSpace ℝ (Fin 1)) 0
    rw [hpre00]; simp [Real.relu_def]
  have hgp : IsZeroNeuronHyperplanesGeneralPosition net x0 := by
    classical
    let a : zeroNeurons net x0.ofLp → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ (patternPreActAffine net (activeNeurons net x0.ofLp) p.1.1 p.1.2).1
    let b : zeroNeurons net x0.ofLp → ℝ :=
      fun p ↦ (patternPreActAffine net (activeNeurons net x0.ofLp) p.1.1 p.1.2).2
    have hx₀ : ∀ p, x0 ∈ hyperplaneSet (a p) (b p) := fun p ↦
      mem_hyperplaneSet_patternPreActAffine_of_mem_zeroNeurons net Subset.rfl
        Set.subset_union_left p
    have hli : LinearIndependent ℝ a := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hc p
      rcases p with ⟨⟨l, i⟩, hp⟩
      fin_cases l; fin_cases i
      let p0 : zeroNeurons net x0.ofLp := ⟨⟨0, 0⟩, hp⟩
      have huniv : (Finset.univ : Finset (zeroNeurons net x0.ofLp)) = {p0} := by
        ext ⟨⟨l', i'⟩, hp'⟩
        fin_cases l'; fin_cases i'
        simp [p0]
      have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hc
      simp only [huniv, Finset.sum_singleton, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply] at hc0
      have hap0 : a p0 0 = 1 := by
        simp [a, p0, patternPreActAffine_def, net]
      rw [hap0, mul_one] at hc0
      exact hc0
    exact isInGeneralPosition_of_mem_iInter_of_linearIndependent hx₀ hli
  have hgrad_x : gradient (fun z ↦ f (z, net.evalEuclidean x0) +
      inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (c (z, net.evalEuclidean x0))) x0 = cx := by
    have hfeq : (fun z ↦ f (z, net.evalEuclidean x0) +
        inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (c (z, net.evalEuclidean x0))) =
        fun z ↦ innerSL ℝ cx z + inner ℝ cy (net.evalEuclidean x0) := by
      ext z; simp [f, Lf]
    rw [hfeq, (((innerSL ℝ cx).hasFDerivAt.add_const _).hasGradientAt).gradient]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
  have hgrad_y : ∀ μ : EuclideanSpace ℝ (Fin 1),
      gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w))) (net.evalEuclidean x0) = cy := by
    intro μ
    have hfeq : (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w))) =
        fun w ↦ innerSL ℝ cy w + (inner ℝ cx x0 + inner ℝ μ (WithLp.toLp 2 ![-1])) := by
      ext w; simp [f, Lf, c]; ring
    rw [hfeq, (((innerSL ℝ cy).hasFDerivAt.add_const _).hasGradientAt).gradient]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
  have hclarke : IsEmbeddedClarkeStationary net f c x0 := by
    refine isEmbeddedClarkeStationary_of_isEmbeddedFactoredStationary net f c x0
      (hass.1.contDiffAt.of_le one_le_two) (hass.2.2.1.contDiffAt.of_le one_le_two) hgp ?_
    refine ⟨fun k ↦ by fin_cases k; simp [c], 0, fun _ _ ↦ 1 / 2, fun _ ↦ le_rfl, by simp,
      ?_, ?_⟩
    · refine ⟨fun l j ha ↦ ?_, fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩, fun l j hi ↦ ?_⟩
      · fin_cases l; fin_cases j
        change 0 < net.preAct x0.ofLp 0 0 at ha
        rw [hpre00] at ha; exact False.elim (lt_irrefl 0 ha)
      · fin_cases l; fin_cases j
        change net.preAct x0.ofLp 0 0 < 0 at hi
        rw [hpre00] at hi; exact False.elim (lt_irrefl 0 hi)
    · rw [hgrad_x, hgrad_y 0]
      apply WithLp.ofLp_injective 2
      ext j; fin_cases j
      simp only [PiLp.add_apply, scaledJacobian_def,
        show Fin.last 1 = (0 : Fin 1).succ from rfl, scaledJacobianPrefix_succ,
        Fin.castSucc_zero, scaledJacobianPrefix_zero, Matrix.one_mul, Matrix.mulVec, dotProduct,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, scaledWeight_apply, net,
        cx, cy, Matrix.cons_val_zero, PiLp.zero_apply]
      change 1 / 2 + (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (1 / 2) * -1 = 0
      simp
  have hnot_st : ¬ IsMPCCStronglyStationary net f c x0 (net.evalLayer x0.ofLp) := by
    rintro ⟨_, _, _, μ, ν₁, ν₂, _, _, _, _, hKKT3, _, _, hbiact⟩
    have hlast_eq : WithLp.toLp 2 (net.evalLayer x0.ofLp (Fin.last 1)) = net.evalEuclidean x0 := by
      ext j; simp [FeedforwardNet.eval_eq_evalLayer_last]
    rw [hlast_eq, hgrad_y μ] at hKKT3
    have hy0 : net.evalLayer x0.ofLp (0 : Fin 1).succ 0 = 0 := by
      rw [FeedforwardNet.evalLayer_succ_eq_relu_preAct, hpre00, Real.relu_of_nonpos le_rfl]
    have haff0 : net.layerAffine 0 (net.evalLayer x0.ofLp (0 : Fin 1).castSucc) 0 = 0 := hpre00
    obtain ⟨h1, h2⟩ := hbiact 0 0 hy0 haff0
    have h3 := congrFun hKKT3 0
    change -1 - ν₁ 0 0 - ν₂ 0 0 = 0 at h3
    linarith
  exact ⟨fun _ ↦ 1, net, f, c, X, x0, hass, hx_mem, hgp, hclarke, hnot_st⟩

/-- Depth-`2` counterexample showing that embedded Clarke stationarity does not imply MPCC strong
stationarity even under positive output gradient: when `SatisfiesGeneralAssumption`, strict
interior feasibility, `IsZeroNeuronHyperplanesGeneralPosition`, and `0 < (\nabla_y f^*)_j` hold
(so the depth-`1` biactive sign obstruction is absent), `IsEmbeddedClarkeStationary` can hold while
`IsMPCCStronglyStationary` fails. -/
theorem exists_mpccStrongStationarity_twoLayer_counterexample :
    ∃ (width : Fin 3 → ℕ) (net : FeedforwardNet 2 width)
      (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 2))) → ℝ)
      (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 2))) →
        EuclideanSpace ℝ (Fin 1))
      (X : Set (EuclideanSpace ℝ (Fin (width 0))))
      (x : EuclideanSpace ℝ (Fin (width 0))),
      SatisfiesGeneralAssumption f c X ∧
      x ∈ X ∧
      IsZeroNeuronHyperplanesGeneralPosition net x ∧
      (∀ j : Fin (width (Fin.last 2)),
        0 < gradient (fun w ↦ f (x, w)) (net.evalEuclidean x) j) ∧
      IsEmbeddedClarkeStationary net f c x ∧
      ¬ IsMPCCStronglyStationary net f c x (net.evalLayer x.ofLp) := by
  obtain ⟨hass, hx, hpos, hcl, hnf⟩ := counterexampleTwoLayer_program_properties
  exact ⟨fun _ ↦ 2, counterexampleTwoLayerNet, counterexampleTwoLayerObj,
    counterexampleTwoLayerConstr, counterexampleTwoLayerDomain, counterexampleTwoLayerX,
    hass, hx, counterexampleTwoLayer_generalPosition, hpos, hcl,
    fun hst ↦ hnf (isEmbeddedFactoredStationary_of_isMPCCStronglyStationary _ _ _ _ hst)⟩

/-- Backward-propagated sensitivity vector along a column-scaled feedforward network:
`backwardGrad net κ gFinal (Fin.last L) = gFinal` and
`backwardGrad net κ gFinal k.castSucc =
  scaledWeight net κ k.succ *ᵥ backwardGrad net κ gFinal k.succ`. -/
def backwardGrad : {L : ℕ} → {width : Fin (L + 2) → ℕ} →
    FeedforwardNet (L + 1) width →
    ((l : Fin (L + 1)) → Fin (width l.succ) → ℝ) →
    (Fin (width (Fin.last (L + 1))) → ℝ) →
    (l : Fin (L + 1)) → Fin (width l.succ) → ℝ
  | 0, _, _, _, gFinal => Fin.lastCases gFinal fun k ↦ Fin.elim0 k
  | L + 1, width, net, κ, gFinal =>
    let net' : FeedforwardNet (L + 1) (fun i : Fin (L + 2) ↦ width i.castSucc) :=
      { weight := fun l ↦ net.weight l.castSucc, bias := fun l ↦ net.bias l.castSucc }
    Fin.lastCases gFinal
      (backwardGrad net' (fun l ↦ κ l.castSucc) (scaledWeight net κ (Fin.last (L + 1)) *ᵥ gFinal))

@[simp]
lemma backwardGrad_last {L : ℕ} {width : Fin (L + 2) → ℕ}
    (net : FeedforwardNet (L + 1) width)
    (κ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ)
    (gFinal : Fin (width (Fin.last (L + 1))) → ℝ) :
    backwardGrad net κ gFinal (Fin.last L) = gFinal := by
  cases L with
  | zero => dsimp only [backwardGrad]; exact Fin.lastCases_last ..
  | succ n => dsimp only [backwardGrad]; exact Fin.lastCases_last ..

lemma backwardGrad_castSucc : {L : ℕ} → {width : Fin (L + 2) → ℕ} →
    (net : FeedforwardNet (L + 1) width) →
    (κ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ) →
    (gFinal : Fin (width (Fin.last (L + 1))) → ℝ) →
    (k : Fin L) →
    backwardGrad net κ gFinal k.castSucc =
      scaledWeight net κ k.succ *ᵥ backwardGrad net κ gFinal k.succ
  | 0, _, _, _, _, k => Fin.elim0 k
  | L + 1, width, net, κ, gFinal, k => by
    let net' : FeedforwardNet (L + 1) (fun i : Fin (L + 2) ↦ width i.castSucc) :=
      { weight := fun l ↦ net.weight l.castSucc, bias := fun l ↦ net.bias l.castSucc }
    refine Fin.lastCases
      (motive := fun k : Fin (L + 1) ↦
        backwardGrad net κ gFinal k.castSucc =
          scaledWeight net κ k.succ *ᵥ backwardGrad net κ gFinal k.succ)
      ?_ ?_ k
    · simp [backwardGrad]
    · intro m
      have h1 : backwardGrad net κ gFinal m.castSucc.castSucc =
          backwardGrad net' (fun l ↦ κ l.castSucc)
            (scaledWeight net κ (Fin.last (L + 1)) *ᵥ gFinal) m.castSucc := by
        dsimp only [backwardGrad]; exact Fin.lastCases_castSucc _
      have h2 : backwardGrad net κ gFinal m.castSucc.succ =
          backwardGrad net' (fun l ↦ κ l.castSucc)
            (scaledWeight net κ (Fin.last (L + 1)) *ᵥ gFinal) m.succ := by
        dsimp only [backwardGrad]; exact Fin.lastCases_castSucc m.succ
      rw [h1, h2]
      exact backwardGrad_castSucc net' (fun l ↦ κ l.castSucc)
        (scaledWeight net κ (Fin.last (L + 1)) *ᵥ gFinal) m

private lemma scaledWeight_mulVec_eq_weight_mulVec_of_scale
    {L : ℕ} {width : Fin (L + 2) → ℕ}
    (net : FeedforwardNet (L + 1) width)
    (κ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ)
    (v : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ) (l : Fin (L + 1)) :
    scaledWeight net κ l *ᵥ v l = net.weight l *ᵥ (fun j ↦ κ l j * v l j) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, scaledWeight_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma eq_backwardGrad_of_step {L : ℕ} {width : Fin (L + 2) → ℕ}
    (net : FeedforwardNet (L + 1) width)
    (κ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ)
    (gFinal : Fin (width (Fin.last (L + 1))) → ℝ)
    (g : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ)
    (hg_last : g (Fin.last L) = gFinal)
    (hg_cast : ∀ k : Fin L, g k.castSucc = scaledWeight net κ k.succ *ᵥ g k.succ) :
    g = backwardGrad net κ gFinal := by
  funext l
  have hind : ∀ (d : ℕ) (m : Fin (L + 1)), L - m.val = d →
      g m = backwardGrad net κ gFinal m := by
    intro d
    induction d with
    | zero =>
      intro m hm
      have hmeq : m = Fin.last L := Fin.ext (by have := m.isLt; simp; omega)
      rw [hmeq, hg_last, backwardGrad_last]
    | succ d ih =>
      intro m hm
      have hlt : m.val < L := by have := m.isLt; omega
      let k : Fin L := ⟨m.val, hlt⟩
      have hmeq : m = k.castSucc := Fin.ext rfl
      rw [hmeq]
      have hksucc : L - k.succ.val = d := by simp [k] at hm ⊢; omega
      rw [hg_cast k, backwardGrad_castSucc, ih k.succ hksucc]
  exact hind (L - l.val) l rfl

/-- Exact multi-layer characterization of MPCC strong stationarity at arbitrary depth `L + 1`:
`(x0, net.evalLayer x0.ofLp)` is MPCC strongly stationary iff there exist multipliers `\mu \ge 0`
with `\langle \mu, c^* \rangle = 0` and an admissible column scaling `\kappa` such that the
factored stationarity equation holds and `backwardGrad net \kappa (\nabla_y \mathcal{L}^*)` is
nonnegative on every zero-preactivation neuron. -/
theorem isMPCCStronglyStationary_iff_factored_nonneg {L m : ℕ} {width : Fin (L + 2) → ℕ}
    (net : FeedforwardNet (L + 1) width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last (L + 1)))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last (L + 1)))) →
      EuclideanSpace ℝ (Fin m))
    (x0 : EuclideanSpace ℝ (Fin (width 0))) :
    IsMPCCStronglyStationary net f c x0 (net.evalLayer x0.ofLp) ↔
      (∀ k : Fin m, c (x0, net.evalEuclidean x0) k ≤ 0) ∧
        ∃ (μ : EuclideanSpace ℝ (Fin m))
          (κ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ),
          (∀ k : Fin m, 0 ≤ μ k) ∧
          inner ℝ μ (c (x0, net.evalEuclidean x0)) = 0 ∧
          IsAdmissibleScaling net x0.ofLp κ ∧
          (gradient (fun z ↦ f (z, net.evalEuclidean x0) +
              inner ℝ μ (c (z, net.evalEuclidean x0))) x0).ofLp +
            scaledJacobian net κ *ᵥ
              (gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w)))
                (net.evalEuclidean x0)).ofLp = 0 ∧
          ∀ (l : Fin (L + 1)) (j : Fin (width l.succ)),
            ⟨l, j⟩ ∈ zeroNeurons net x0.ofLp →
              0 ≤ backwardGrad net κ
                (gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w)))
                  (net.evalEuclidean x0)).ofLp l j := by
  have hlast_eq :
      WithLp.toLp 2 (net.evalLayer x0.ofLp (Fin.last (L + 1))) = net.evalEuclidean x0 := by
    ext j; simp [FeedforwardNet.eval_eq_evalLayer_last]
  constructor
  · rintro ⟨hc_le, _, _, μ, ν₁, ν₂, hμ_nonneg, hcomp_c, hKKT1, hKKT2, hKKT3,
      hν₁_pos, hν₂_pos, hbiact⟩
    rw [hlast_eq] at hc_le hcomp_c hKKT1 hKKT3
    let gFinal : Fin (width (Fin.last (L + 1))) → ℝ :=
      (gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w))) (net.evalEuclidean x0)).ofLp
    let g : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ := fun l ↦
      if h : l = Fin.last L then h ▸ gFinal
      else
        let k : Fin L := ⟨l.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp l.isLt)
          (Fin.val_ne_of_ne h)⟩
        net.weight k.succ *ᵥ ν₂ k.succ
    have hg_last : g (Fin.last L) = gFinal := by simp [g]
    have hg_cast : ∀ k : Fin L, g k.castSucc = net.weight k.succ *ᵥ ν₂ k.succ := by
      intro k
      simp only [g, Fin.castSucc_ne_last k, ↓reduceDIte]
      rfl
    have hg_kkt : ∀ (l : Fin (L + 1)), ν₁ l + ν₂ l = g l := by
      refine Fin.lastCases ?_ ?_
      · rw [hg_last]
        ext j
        have hj := congrFun hKKT3 j
        simp only [Pi.zero_apply] at hj
        simp only [Pi.add_apply, gFinal]
        linarith
      · intro k
        rw [hg_cast k]
        ext j
        have hj := congrFun (hKKT2 k) j
        simp only [Pi.zero_apply] at hj
        simp only [Pi.add_apply]
        linarith
    let κ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ := fun l j ↦
      if net.preAct x0.ofLp l j < 0 then 0
      else if 0 < net.preAct x0.ofLp l j then 1
      else if g l j = 0 then 0 else ν₂ l j / g l j
    have hκ_adm : IsAdmissibleScaling net x0.ofLp κ := by
      refine ⟨fun l j ha ↦ ?_, fun l j hz ↦ ?_, fun l j hi ↦ ?_⟩
      · rw [mem_activeNeurons_iff] at ha
        have hnotlt : ¬ net.preAct x0.ofLp l j < 0 := not_lt.mpr ha.le
        simp only [κ, hnotlt, ha, ↓reduceIte]
      · rw [mem_zeroNeurons_iff] at hz
        have hy0 : net.evalLayer x0.ofLp l.succ j = 0 := by
          rw [FeedforwardNet.evalLayer_succ_eq_relu_preAct, hz, Real.relu_of_nonpos le_rfl]
        obtain ⟨h1_nonneg, h2_nonneg⟩ := hbiact l j hy0 hz
        have hg_eq : ν₁ l j + ν₂ l j = g l j := congrFun (hg_kkt l) j
        have h2_le_g : ν₂ l j ≤ g l j := by linarith
        simp only [κ, hz, lt_irrefl, ↓reduceIte]
        by_cases hg0 : g l j = 0
        · simp [hg0]
        · simp only [hg0, ↓reduceIte]
          have hg_pos : 0 < g l j := lt_of_le_of_ne (le_trans h2_nonneg h2_le_g) (Ne.symm hg0)
          exact ⟨div_nonneg h2_nonneg hg_pos.le, (div_le_one hg_pos).mpr h2_le_g⟩
      · rw [mem_inactiveNeurons_iff] at hi
        simp only [κ, hi, ↓reduceIte]
    have hcomp_κ : ∀ (l : Fin (L + 1)) (j : Fin (width l.succ)), κ l j * g l j = ν₂ l j := by
      intro l j
      rcases lt_trichotomy (net.preAct x0.ofLp l j) 0 with hlt | heq | hgt
      · have hy0 : net.evalLayer x0.ofLp l.succ j = 0 := by
          rw [FeedforwardNet.evalLayer_succ_eq_relu_preAct, Real.relu_of_nonpos hlt.le]
        have hlt_aff : net.layerAffine l (net.evalLayer x0.ofLp l.castSucc) j <
            net.evalLayer x0.ofLp l.succ j := by
          rw [hy0]; exact hlt
        have hν₂0 : ν₂ l j = 0 := hν₂_pos l j hlt_aff
        simp only [κ, hlt, ↓reduceIte, zero_mul, hν₂0]
      · have hy0 : net.evalLayer x0.ofLp l.succ j = 0 := by
          rw [FeedforwardNet.evalLayer_succ_eq_relu_preAct, heq, Real.relu_of_nonpos le_rfl]
        obtain ⟨h1_nonneg, h2_nonneg⟩ := hbiact l j hy0 heq
        have hg_eq : ν₁ l j + ν₂ l j = g l j := congrFun (hg_kkt l) j
        simp only [κ, heq, lt_irrefl, ↓reduceIte]
        by_cases hg0 : g l j = 0
        · simp only [hg0, ↓reduceIte, mul_zero]; linarith
        · simp only [hg0, ↓reduceIte]; exact div_mul_cancel₀ _ hg0
      · have hnotlt : ¬ net.preAct x0.ofLp l j < 0 := not_lt.mpr hgt.le
        have hy_pos : 0 < net.evalLayer x0.ofLp l.succ j := by
          rw [FeedforwardNet.evalLayer_succ_eq_relu_preAct, Real.relu_of_nonneg hgt.le]; exact hgt
        have hν₁0 : ν₁ l j = 0 := hν₁_pos l j hy_pos
        have hg_eq : ν₁ l j + ν₂ l j = g l j := congrFun (hg_kkt l) j
        simp only [κ, hnotlt, hgt, ↓reduceIte, one_mul]; linarith
    have hstep := scaledWeight_mulVec_eq_weight_mulVec_of_step net κ g ν₂ hcomp_κ
    have hg_eq_bg : g = backwardGrad net κ gFinal :=
      eq_backwardGrad_of_step net κ gFinal g hg_last fun k ↦ by rw [hg_cast k, hstep k.succ]
    have hjac := scaledJacobian_mulVec_eq_weight_zero_mulVec net κ g ν₂ gFinal hg_last hg_cast
      hcomp_κ
    refine ⟨hc_le, μ, κ, hμ_nonneg, hcomp_c, hκ_adm, ?_, ?_⟩
    · ext i
      have hi := congrFun hKKT1 i
      have hjac_i := congrFun hjac i
      dsimp only [gFinal] at hjac_i
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith
    · intro l j hz
      rw [mem_zeroNeurons_iff] at hz
      have hy0 : net.evalLayer x0.ofLp l.succ j = 0 := by
        rw [FeedforwardNet.evalLayer_succ_eq_relu_preAct, hz, Real.relu_of_nonpos le_rfl]
      obtain ⟨h1_nonneg, h2_nonneg⟩ := hbiact l j hy0 hz
      have hg_eq : ν₁ l j + ν₂ l j = g l j := congrFun (hg_kkt l) j
      have hbg_l : backwardGrad net κ gFinal l j = g l j :=
        congrFun (congrFun hg_eq_bg.symm l) j
      dsimp only [gFinal] at hbg_l
      rw [hbg_l]
      linarith
  · rintro ⟨hc_le, μ, κ, hμ_nonneg, hcomp_c, hκ_adm, hgrad, hbg_nonneg⟩
    let gFinal : Fin (width (Fin.last (L + 1))) → ℝ :=
      (gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w))) (net.evalEuclidean x0)).ofLp
    let g : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ := backwardGrad net κ gFinal
    let ν₁ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ := fun l j ↦ (1 - κ l j) * g l j
    let ν₂ : (l : Fin (L + 1)) → Fin (width l.succ) → ℝ := fun l j ↦ κ l j * g l j
    have hg_sum : ∀ (l : Fin (L + 1)) (j : Fin (width l.succ)), ν₁ l j + ν₂ l j = g l j := by
      intro l j; simp only [ν₁, ν₂]; ring
    have hstep_ν₂ : ∀ l : Fin (L + 1),
        net.weight l *ᵥ ν₂ l = scaledWeight net κ l *ᵥ g l := fun l ↦
      (scaledWeight_mulVec_eq_weight_mulVec_of_scale net κ g l).symm
    have hjac_g : scaledJacobian net κ *ᵥ gFinal = net.weight 0 *ᵥ ν₂ 0 :=
      scaledJacobian_mulVec_eq_weight_zero_mulVec net κ g ν₂ gFinal
        (backwardGrad_last net κ gFinal)
        (fun k ↦ by dsimp only [g]; rw [backwardGrad_castSucc, hstep_ν₂])
        (fun _ _ ↦ rfl)
    refine ⟨hc_le, FeedforwardNet.evalLayer_zero net x0.ofLp,
      fun l j ↦ (isReLUCC_iff_eq_relu _ _).mpr (by simp),
      μ, ν₁, ν₂, hμ_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlast_eq]; exact hcomp_c
    · rw [hlast_eq]
      ext i
      have hi := congrFun hgrad i
      have hj_i := congrFun hjac_g i
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith
    · intro k
      ext j
      have hcast := congrFun (backwardGrad_castSucc net κ gFinal k) j
      rw [hstep_ν₂ k.succ]
      simp only [Pi.zero_apply]
      linarith [hg_sum k.castSucc j]
    · rw [hlast_eq]
      ext j
      have hlast_g := congrFun (backwardGrad_last net κ gFinal) j
      simp only [Pi.zero_apply]
      linarith [hg_sum (Fin.last L) j]
    · intro l j hy_pos
      rw [FeedforwardNet.evalLayer_succ_eq_relu_preAct] at hy_pos
      have ha_pos : 0 < net.preAct x0.ofLp l j := by
        by_contra hle
        rw [Real.relu_of_nonpos (not_lt.mp hle)] at hy_pos
        exact lt_irrefl 0 hy_pos
      have hκ1 : κ l j = 1 := hκ_adm.1 l j ha_pos
      simp [ν₁, hκ1]
    · intro l j hlt
      rw [FeedforwardNet.evalLayer_succ_eq_relu_preAct] at hlt
      have ha_neg : net.preAct x0.ofLp l j < 0 := by
        by_contra hge
        rw [Real.relu_of_nonneg (not_lt.mp hge)] at hlt
        exact lt_irrefl _ hlt
      have hκ0 : κ l j = 0 := hκ_adm.2.2 l j ha_neg
      simp [ν₂, hκ0]
    · intro l j _ ha0
      have hz : ⟨l, j⟩ ∈ zeroNeurons net x0.ofLp := ha0
      obtain ⟨hκ0, hκ1⟩ := hκ_adm.2.1 l j hz
      have hg_nonneg : 0 ≤ g l j := hbg_nonneg l j hz
      exact ⟨mul_nonneg (sub_nonneg.mpr hκ1) hg_nonneg, mul_nonneg hκ0 hg_nonneg⟩

/-- Exact depth-`1` characterization (`L = 1`) of MPCC strong stationarity under general position:
`(x0, net.evalLayer x0.ofLp)` is MPCC strongly stationary iff `x0` is embedded Clarke stationary
and every zero-preactivation output neuron `j` satisfies `0 \le (\nabla_y \mathcal{L}^*)_j`. -/
theorem isMPCCStronglyStationary_oneLayer_iff {m : ℕ} {width : Fin 2 → ℕ}
    (net : FeedforwardNet 1 width)
    (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 1))) → ℝ)
    (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 1))) →
      EuclideanSpace ℝ (Fin m))
    (x0 : EuclideanSpace ℝ (Fin (width 0)))
    (hf : ContDiffAt ℝ 1 f (x0, net.evalEuclidean x0))
    (hc : ContDiffAt ℝ 1 c (x0, net.evalEuclidean x0))
    (hgp : IsZeroNeuronHyperplanesGeneralPosition net x0) :
    IsMPCCStronglyStationary net f c x0 (net.evalLayer x0.ofLp) ↔
      (∀ k : Fin m, c (x0, net.evalEuclidean x0) k ≤ 0) ∧
        ∃ μ : EuclideanSpace ℝ (Fin m),
          (∀ k : Fin m, 0 ≤ μ k) ∧
          inner ℝ μ (c (x0, net.evalEuclidean x0)) = 0 ∧
          (0 : EuclideanSpace ℝ (Fin (width 0))) ∈
            clarkeGradSubdiff (embeddedLagrangian f c μ net) x0 ∧
          ∀ i : Fin (width 1),
            ⟨0, i⟩ ∈ zeroNeurons net x0.ofLp →
              0 ≤ (gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w)))
                (net.evalEuclidean x0)).ofLp i := by
  rw [isMPCCStronglyStationary_iff_factored_nonneg net f c x0]
  have hconv := (convex_admissibleJacobianCLMs_one_layer net x0.ofLp).convexHull_eq
  have hcj := clarkeJacobian_eq_convexHull_admissibleJacobianCLMs_of_isInGeneralPosition net x0 hgp
  simp only [exists_and_left]
  refine and_congr_right fun _ ↦ exists_congr fun μ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [clarkeGradSubdiff_embeddedLagrangian_eq net f c μ x0 hf hc, hcj, hconv]
  simp only [Set.mem_image, mem_admissibleJacobianCLMs_iff]
  have hbg0 : ∀ (κ' : (l : Fin (0 + 1)) → Fin (width l.succ) → ℝ) (i : Fin (width 1)),
      backwardGrad net κ'
        (gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w))) (net.evalEuclidean x0)).ofLp 0 i =
      (gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w))) (net.evalEuclidean x0)).ofLp i :=
    fun κ' i ↦ congrFun (backwardGrad_last net κ' _) i
  constructor
  · rintro ⟨κ, hκ, hgrad, hnonneg⟩
    refine ⟨⟨scaledJacobianCLM net κ, ⟨κ, hκ, rfl⟩, ?_⟩, fun i hi ↦ ?_⟩
    · apply WithLp.ofLp_injective 2
      rw [adjoint_scaledJacobianCLM_eq]
      exact hgrad
    · rw [← hbg0 κ i]
      exact hnonneg 0 i hi
  · rintro ⟨⟨_, ⟨κ, hκ, rfl⟩, hgrad⟩, hnonneg⟩
    refine ⟨κ, hκ, ?_, fun l i hi ↦ ?_⟩
    · have h0 := congrArg WithLp.ofLp hgrad
      rw [adjoint_scaledJacobianCLM_eq] at h0
      exact h0
    · fin_cases l
      change 0 ≤ backwardGrad net κ
        (gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w))) (net.evalEuclidean x0)).ofLp 0 i
      rw [hbg0 κ i]
      exact hnonneg i hi

/-- Non-degenerate 2-layer positive witness for `IsMPCCStronglyStationary` with biactive zero
neurons in both layers: on `(counterexampleTwoLayerNet, counterexampleTwoLayerX)` with
$f(x, y) = -\frac{1}{4} x_0 - \frac{3}{2} x_1 + 2 y_0 + 3 y_1$, $c(x, y) = [-1]$, and
$X = \overline{B}(0, 2)$, `SatisfiesGeneralAssumption`, interior feasibility,
`IsZeroNeuronHyperplanesGeneralPosition`, `IsEmbeddedFactoredStationary`,
`IsEmbeddedClarkeStationary`, and `IsMPCCStronglyStationary` hold simultaneously. -/
theorem exists_concrete_mpccStrongStationarity_twoLayer_witness :
    ∃ (width : Fin 3 → ℕ) (net : FeedforwardNet 2 width)
      (f : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 2))) → ℝ)
      (c : EuclideanSpace ℝ (Fin (width 0)) × EuclideanSpace ℝ (Fin (width (Fin.last 2))) →
        EuclideanSpace ℝ (Fin 1))
      (X : Set (EuclideanSpace ℝ (Fin (width 0))))
      (x : EuclideanSpace ℝ (Fin (width 0)))
      (h0 : 0 < width (0 : Fin 2).succ) (h1 : 1 < width (1 : Fin 2).succ),
      SatisfiesGeneralAssumption f c X ∧
      x ∈ X ∧
      IsZeroNeuronHyperplanesGeneralPosition net x ∧
      (⟨0, ⟨0, h0⟩⟩ : (l : Fin 2) × Fin (width l.succ)) ∈ zeroNeurons net x.ofLp ∧
      (⟨1, ⟨1, h1⟩⟩ : (l : Fin 2) × Fin (width l.succ)) ∈ zeroNeurons net x.ofLp ∧
      IsMPCCStronglyStationary net f c x (net.evalLayer x.ofLp) ∧
      IsEmbeddedFactoredStationary net f c x ∧
      IsEmbeddedClarkeStationary net f c x := by
  let cx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 4, -3 / 2]
  let cy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  let Lf : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (innerSL ℝ cx).comp (ContinuousLinearMap.fst ℝ _ _) +
      (innerSL ℝ cy).comp (ContinuousLinearMap.snd ℝ _ _)
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := ⇑Lf
  let c : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    counterexampleTwoLayerConstr
  let X : Set (EuclideanSpace ℝ (Fin 2)) := counterexampleTwoLayerDomain
  let x0 : EuclideanSpace ℝ (Fin 2) := counterexampleTwoLayerX
  have hass : SatisfiesGeneralAssumption f c X :=
    ⟨(Lf.contDiff : ContDiff ℝ 2 Lf), Lf.toLinearMap.convexOn convex_univ,
      contDiff_const, fun _ ↦ convexOn_const _ convex_univ,
      convex_closedBall 0 2, isCompact_closedBall 0 2⟩
  have hx_mem : x0 ∈ X := by
    rw [show X = Metric.closedBall 0 2 from rfl, Metric.mem_closedBall, dist_zero_right,
      counterexampleTwoLayerX_norm]
    norm_num
  have hpre := counterexampleTwoLayer_preAct
  have hgrad_x : ∀ μ : EuclideanSpace ℝ (Fin 1),
      gradient (fun z ↦ f (z, counterexampleTwoLayerNet.evalEuclidean x0) +
        inner ℝ μ (c (z, counterexampleTwoLayerNet.evalEuclidean x0))) x0 = cx := by
    intro μ
    have hfeq : (fun z ↦ f (z, counterexampleTwoLayerNet.evalEuclidean x0) +
        inner ℝ μ (c (z, counterexampleTwoLayerNet.evalEuclidean x0))) =
        fun z ↦ innerSL ℝ cx z +
          (inner ℝ cy (counterexampleTwoLayerNet.evalEuclidean x0) +
            inner ℝ μ (WithLp.toLp 2 ![-1])) := by
      ext z
      simp only [f, Lf, c, counterexampleTwoLayerConstr_apply, FunLike.coe_add,
        Pi.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, add_assoc]
    rw [hfeq, (((innerSL ℝ cx).hasFDerivAt.add_const _).hasGradientAt).gradient]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
  have hgrad_y : ∀ μ : EuclideanSpace ℝ (Fin 1),
      gradient (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w)))
        (counterexampleTwoLayerNet.evalEuclidean x0) = cy := by
    intro μ
    have hfeq : (fun w ↦ f (x0, w) + inner ℝ μ (c (x0, w))) =
        fun w ↦ innerSL ℝ cy w +
          (inner ℝ cx x0 + inner ℝ μ (WithLp.toLp 2 ![-1])) := by
      ext w
      simp only [f, Lf, c, counterexampleTwoLayerConstr_apply, FunLike.coe_add,
        Pi.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply]
      ring
    rw [hfeq, (((innerSL ℝ cy).hasFDerivAt.add_const _).hasGradientAt).gradient]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
  let κ : (l : Fin 2) → Fin 2 → ℝ := fun l j ↦
    if (l = 0 ∧ j = 0) ∨ (l = 1 ∧ j = 1) then 1 / 2 else 1
  have hκ_adm : IsAdmissibleScaling counterexampleTwoLayerNet x0.ofLp κ := by
    refine ⟨fun l i ha ↦ ?_, fun l i _ ↦ ?_, fun l i hi ↦ ?_⟩
    · rw [mem_activeNeurons_iff] at ha
      fin_cases l <;> fin_cases i
      · change 0 < counterexampleTwoLayerNet.preAct x0.ofLp 0 0 at ha; linarith [hpre.1]
      · simp [κ]
      · simp [κ]
      · change 0 < counterexampleTwoLayerNet.preAct x0.ofLp 1 1 at ha; linarith [hpre.2.2.2]
    · by_cases h : (l = 0 ∧ i = 0) ∨ (l = 1 ∧ i = 1) <;> simp [κ, h]; norm_num
    · rw [mem_inactiveNeurons_iff] at hi
      fin_cases l <;> fin_cases i
      · change counterexampleTwoLayerNet.preAct x0.ofLp 0 0 < 0 at hi; linarith [hpre.1]
      · change counterexampleTwoLayerNet.preAct x0.ofLp 0 1 < 0 at hi; linarith [hpre.2.1]
      · change counterexampleTwoLayerNet.preAct x0.ofLp 1 0 < 0 at hi; linarith [hpre.2.2.1]
      · change counterexampleTwoLayerNet.preAct x0.ofLp 1 1 < 0 at hi; linarith [hpre.2.2.2]
  have hm := counterexampleTwoLayer_scaledJacobian_formula
    (by simp [κ] : κ 0 1 = 1) (by simp [κ] : κ 1 0 = 1)
  have hstat_vec : (gradient (fun z ↦ f (z, counterexampleTwoLayerNet.evalEuclidean x0) +
      inner ℝ (0 : EuclideanSpace ℝ (Fin 1))
        (c (z, counterexampleTwoLayerNet.evalEuclidean x0))) x0).ofLp +
      scaledJacobian counterexampleTwoLayerNet κ *ᵥ
        (gradient (fun w ↦ f (x0, w) + inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (c (x0, w)))
          (counterexampleTwoLayerNet.evalEuclidean x0)).ofLp = 0 := by
    rw [hgrad_x 0, hgrad_y 0, hm]
    ext i; fin_cases i <;>
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, cx, cy, κ, Pi.zero_apply]
      norm_num
  have hbg_nonneg : ∀ (l : Fin 2) (j : Fin 2),
      ⟨l, j⟩ ∈ zeroNeurons counterexampleTwoLayerNet x0.ofLp →
        0 ≤ backwardGrad counterexampleTwoLayerNet κ
          (gradient (fun w ↦ f (x0, w) + inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (c (x0, w)))
            (counterexampleTwoLayerNet.evalEuclidean x0)).ofLp l j := by
    intro l j hz
    rw [mem_zeroNeurons_iff] at hz
    fin_cases l <;> fin_cases j
    · change 0 ≤ backwardGrad counterexampleTwoLayerNet κ
        (gradient (fun w ↦ f (x0, w) + inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (c (x0, w)))
          (counterexampleTwoLayerNet.evalEuclidean x0)).ofLp (0 : Fin 1).castSucc 0
      rw [backwardGrad_castSucc, show (0 : Fin 1).succ = Fin.last 1 from rfl,
        backwardGrad_last, hgrad_y 0]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, scaledWeight_apply, cy, κ,
        show (Fin.last 1 : Fin 2) = 1 from rfl]
      rw [counterexampleTwoLayerNet_weight_one]
      norm_num [Matrix.of_apply]
    · change counterexampleTwoLayerNet.preAct x0.ofLp 0 1 = 0 at hz; linarith [hpre.2.1]
    · change counterexampleTwoLayerNet.preAct x0.ofLp 1 0 = 0 at hz; linarith [hpre.2.2.1]
    · change 0 ≤ backwardGrad counterexampleTwoLayerNet κ
        (gradient (fun w ↦ f (x0, w) + inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) (c (x0, w)))
          (counterexampleTwoLayerNet.evalEuclidean x0)).ofLp (Fin.last 1) 1
      rw [backwardGrad_last, hgrad_y 0]
      simp [cy]
  have hst : IsMPCCStronglyStationary counterexampleTwoLayerNet f c x0
      (counterexampleTwoLayerNet.evalLayer x0.ofLp) := by
    rw [isMPCCStronglyStationary_iff_factored_nonneg counterexampleTwoLayerNet f c x0]
    refine ⟨fun k ↦ ?_, 0, κ, fun _ ↦ le_rfl, by simp, hκ_adm, hstat_vec, hbg_nonneg⟩
    fin_cases k
    simp only [c, counterexampleTwoLayerConstr_apply, PiLp.toLp_apply]
    norm_num
  have hfac := isEmbeddedFactoredStationary_of_isMPCCStronglyStationary
    counterexampleTwoLayerNet f c x0 hst
  have hclarke := isEmbeddedClarkeStationary_of_isMPCCStronglyStationary
    counterexampleTwoLayerNet f c x0
    (hass.1.contDiffAt.of_le one_le_two) (hass.2.2.1.contDiffAt.of_le one_le_two)
    counterexampleTwoLayer_generalPosition hst
  exact ⟨fun _ ↦ 2, counterexampleTwoLayerNet, f, c, X, x0, by norm_num, by norm_num, hass,
    hx_mem, counterexampleTwoLayer_generalPosition, hpre.1, hpre.2.2.2, hst, hfac, hclarke⟩

end EquivStatMulti

end Papers.arxiv_2111_10489

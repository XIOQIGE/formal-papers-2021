module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav, "Hemivariational Inequalities on
Graphs", arXiv:2106.05136 (v1), https://arxiv.org/abs/2106.05136. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2106_05136.AbstractSurjectivity
public import Papers.arxiv_2106_05136.NonconvexSumFunctional
public import Papers.arxiv_2106_05136.WeightedGraphCompactness

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Elliptic Hemivariational Inequalities on Locally Finite Graphs

Formalization of Section 4 ("Existence Result for elliptic problem", `main.tex`, lines 448–603)
of Nouhayla Ait Oussaid, Khalid Akhlil, Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav,
*Hemivariational Inequalities on Graphs* (`arXiv:2106.05136v1`).

## Main declarations

- `Papers.arxiv_2106_05136.IsSymmetricEdgeWeight`,
  `Papers.arxiv_2106_05136.HasGraphWeightBounds`,
  `Papers.arxiv_2106_05136.HasGraphWeightBoundsInv`: hypothesis $\mathsf{H}(\mathsf{G})$ and
  its ratio-inverted form.
- `Papers.arxiv_2106_05136.graphLaplacianBilinear`,
  `Papers.arxiv_2106_05136.graphLaplacianDualOp`,
  `Papers.arxiv_2106_05136.graphLaplacianOp`,
  `Papers.arxiv_2106_05136.graphLaplacianPointwise`,
  `Papers.arxiv_2106_05136.graphLaplacianPointwise_tsum_eq_bilinear`,
  `Papers.arxiv_2106_05136.coercive_graphLaplacianBilinear`,
  `Papers.arxiv_2106_05136.abs_graphLaplacianBilinear_le`,
  `Papers.arxiv_2106_05136.strongMonotone_graphLaplacianDualOp`: discrete elliptic operator
  $\mathscr{L}_{\gamma,\kappa}^{\mathsf{G}}$, Riesz realizations, discrete Green identity,
  coercivity, boundedness, and strong monotonicity.
- `Papers.arxiv_2106_05136.IsEllipticInclusionSol`,
  `Papers.arxiv_2106_05136.IsEllipticWeakSol`,
  `Papers.arxiv_2106_05136.isEllipticWeakSol_of_isEllipticInclusionSol`,
  `Papers.arxiv_2106_05136.isEllipticInclusionSol_iff_isEllipticWeakSol_of_isClarkeRegular`,
  `Papers.arxiv_2106_05136.isEllipticInclusionSol_iff_isEllipticWeakSol_of_isClarkeRegular_neg`:
  inclusion and weak formulations and Clarke-regularity equivalences.
- `Papers.arxiv_2106_05136.graphLaplacianAddClarkeSubdiff`,
  `Papers.arxiv_2106_05136.isCoerciveOp_graphLaplacianAddClarkeSubdiff`,
  `Papers.arxiv_2106_05136.isPseudomonotoneOp_graphLaplacianAddClarkeSubdiff`,
  `Papers.arxiv_2106_05136.exists_ellipticInclusionSol`,
  `Papers.arxiv_2106_05136.exists_ellipticWeakSol`: Theorem 4.2 (``).
- `Papers.arxiv_2106_05136.HasMonotoneClarkeGrowth`,
  `Papers.arxiv_2106_05136.unique_ellipticWeakSol`,
  `Papers.arxiv_2106_05136.existsUnique_ellipticWeakSol`: hypothesis $\mathsf{H}(\mathsf{j}^0)$
  and Theorem 4.3.
- `Papers.arxiv_2106_05136.counterexample_weightBounds_coercivity`: single-vertex counterexample
  for the ratio orientation in `(G_2)`.

## Source correspondence

- Section 4 (`main.tex`, lines 451–455): `IsSymmetricEdgeWeight`, `HasGraphWeightBounds`,
  `HasGraphWeightBoundsInv`.
- Section 4 (`main.tex`, lines 458–462, 502–519, ``, ``):
  `graphLaplacianBilinear`, `graphLaplacianDualOp`, `graphLaplacianOp`, `graphLaplacianPointwise`,
  `graphLaplacianPointwise_tsum_eq_bilinear`, `coercive_graphLaplacianBilinear`,
  `abs_graphLaplacianBilinear_le`, `strongMonotone_graphLaplacianDualOp`.
- Section 4 (`main.tex`, lines 466–493, ``, ``, ``,
  Definition 4.1): `IsEllipticInclusionSol`, `IsEllipticWeakSol`,
  `isEllipticWeakSol_of_isEllipticInclusionSol`, regularity equivalences.
- Theorem 4.2 (`main.tex`, lines 495–573, ``):
  `isCoerciveOp_graphLaplacianAddClarkeSubdiff`,
  `isPseudomonotoneOp_graphLaplacianAddClarkeSubdiff`, `exists_ellipticInclusionSol`,
  `exists_ellipticWeakSol`, and `_of_inv` corollaries.
- Theorem 4.3 (`main.tex`, lines 575–603): `HasMonotoneClarkeGrowth`, `unique_ellipticWeakSol`,
  `existsUnique_ellipticWeakSol`, and `_of_inv` corollaries.

## Formalization Notes

- Statement discrepancy in Section 4 (`main.tex`, lines 454, 498, 510–516, 582,
  `arXiv:2106.05136v1`): `(G_2)` writes
  $\underline{\alpha}_\mu \kappa(\mathsf{v}) \le \mu(\mathsf{v}) \le
  \overline{\alpha}_\mu \kappa(\mathsf{v})$, whereas lines 510–516 bound
  $\kappa(\mathsf{v}) / \mu(\mathsf{v})$ by $\underline{\alpha}_\mu$ and $\overline{\alpha}_\mu$.
  Literal `(G_2)` yields coercivity constant
  $\min(\underline{\alpha}_\gamma / 2, \overline{\alpha}_\mu^{-1})$ and continuity constant
  $\max(\overline{\alpha}_\gamma / 2, \underline{\alpha}_\mu^{-1})$, while the paper's constants
  hold under `HasGraphWeightBoundsInv` (`counterexample_weightBounds_coercivity`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

universe u

namespace Papers.arxiv_2106_05136

/-! ### Graph Weight Bounds `H(G)` -/

section WeightBounds

variable {V : Type u}

/-- Symmetry of a directed edge weight `γ : G.edgeSet → ℝ`: `γ(v, w) = γ(w, v)`. -/
def IsSymmetricEdgeWeight (G : WeightedDigraph V) (γ : G.edgeSet → ℝ) : Prop :=
  ∀ {v w : V} (he : (v, w) ∈ G.edgeSet) (hswap : (w, v) ∈ G.edgeSet),
    γ ⟨(v, w), he⟩ = γ ⟨(w, v), hswap⟩

/-- Definitional unfolding of `IsSymmetricEdgeWeight`. -/
theorem isSymmetricEdgeWeight_def (G : WeightedDigraph V) (γ : G.edgeSet → ℝ) :
    IsSymmetricEdgeWeight G γ ↔
      ∀ {v w : V} (he : (v, w) ∈ G.edgeSet) (hswap : (w, v) ∈ G.edgeSet),
        γ ⟨(v, w), he⟩ = γ ⟨(w, v), hswap⟩ := Iff.rfl

/-- Hypothesis `H(G)` (lines 453–454): `αGammaLow * ρ(e) ≤ γ(e) ≤ αGammaHigh * ρ(e)` and
`αMuLow * κ(v) ≤ μ(v) ≤ αMuHigh * κ(v)`. -/
def HasGraphWeightBounds (G : WeightedDigraph V) (γ : G.edgeSet → ℝ) (κ : V → ℝ)
    (αGammaLow αGammaHigh αMuLow αMuHigh : ℝ) : Prop :=
  0 < αGammaLow ∧ 0 < αGammaHigh ∧
    (∀ e : G.edgeSet, αGammaLow * G.ρ e ≤ γ e ∧ γ e ≤ αGammaHigh * G.ρ e) ∧
    0 < αMuLow ∧ 0 < αMuHigh ∧
    (∀ v : V, αMuLow * κ v ≤ G.μ v ∧ G.μ v ≤ αMuHigh * κ v)

/-- Definitional unfolding of `HasGraphWeightBounds`. -/
theorem hasGraphWeightBounds_def (G : WeightedDigraph V) (γ : G.edgeSet → ℝ) (κ : V → ℝ)
    (αGammaLow αGammaHigh αMuLow αMuHigh : ℝ) :
    HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh ↔
      0 < αGammaLow ∧ 0 < αGammaHigh ∧
        (∀ e : G.edgeSet, αGammaLow * G.ρ e ≤ γ e ∧ γ e ≤ αGammaHigh * G.ρ e) ∧
        0 < αMuLow ∧ 0 < αMuHigh ∧
        (∀ v : V, αMuLow * κ v ≤ G.μ v ∧ G.μ v ≤ αMuHigh * κ v) := Iff.rfl

/-- Ratio-inverted vertex weight bounds `αMuLow * μ(v) ≤ κ(v) ≤ αMuHigh * μ(v)` matching
lines 510–516 of `arXiv:2106.05136v1`. -/
def HasGraphWeightBoundsInv (G : WeightedDigraph V) (γ : G.edgeSet → ℝ) (κ : V → ℝ)
    (αGammaLow αGammaHigh αMuLow αMuHigh : ℝ) : Prop :=
  0 < αGammaLow ∧ 0 < αGammaHigh ∧
    (∀ e : G.edgeSet, αGammaLow * G.ρ e ≤ γ e ∧ γ e ≤ αGammaHigh * G.ρ e) ∧
    0 < αMuLow ∧ 0 < αMuHigh ∧
    (∀ v : V, αMuLow * G.μ v ≤ κ v ∧ κ v ≤ αMuHigh * G.μ v)

/-- Definitional unfolding of `HasGraphWeightBoundsInv`. -/
theorem hasGraphWeightBoundsInv_def (G : WeightedDigraph V) (γ : G.edgeSet → ℝ) (κ : V → ℝ)
    (αGammaLow αGammaHigh αMuLow αMuHigh : ℝ) :
    HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh ↔
      0 < αGammaLow ∧ 0 < αGammaHigh ∧
        (∀ e : G.edgeSet, αGammaLow * G.ρ e ≤ γ e ∧ γ e ≤ αGammaHigh * G.ρ e) ∧
        0 < αMuLow ∧ 0 < αMuHigh ∧
        (∀ v : V, αMuLow * G.μ v ≤ κ v ∧ κ v ≤ αMuHigh * G.μ v) := Iff.rfl

/-- `HasGraphWeightBounds` implies `HasGraphWeightBoundsInv` with `αMuHigh⁻¹`, `αMuLow⁻¹`. -/
theorem HasGraphWeightBounds.toInv {G : WeightedDigraph V} {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) :
    HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuHigh⁻¹ αMuLow⁻¹ := by
  rcases hG with ⟨hγL, hγH, hγ, hμL, hμH, hμ⟩
  exact ⟨hγL, hγH, hγ, inv_pos.mpr hμH, inv_pos.mpr hμL, fun v ↦
    ⟨(inv_mul_le_iff₀ hμH).mpr (hμ v).2, (le_inv_mul_iff₀ hμL).mpr (hμ v).1⟩⟩

/-- `HasGraphWeightBoundsInv` implies `HasGraphWeightBounds` with `αMuHigh⁻¹`, `αMuLow⁻¹`. -/
theorem HasGraphWeightBoundsInv.toBounds {G : WeightedDigraph V} {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) :
    HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuHigh⁻¹ αMuLow⁻¹ := by
  rcases hG with ⟨hγL, hγH, hγ, hμL, hμH, hμ⟩
  exact ⟨hγL, hγH, hγ, inv_pos.mpr hμH, inv_pos.mpr hμL, fun v ↦
    ⟨(inv_mul_le_iff₀ hμH).mpr (hμ v).2, (le_inv_mul_iff₀ hμL).mpr (hμ v).1⟩⟩

/-- Strict positivity of `γ e` under `HasGraphWeightBounds`. -/
theorem HasGraphWeightBounds.γ_pos {G : WeightedDigraph V} {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (e : G.edgeSet) :
    0 < γ e :=
  lt_of_lt_of_le (mul_pos hG.1 (G.ρ_pos e)) (hG.2.2.1 e).1

/-- Strict positivity of `κ v` under `HasGraphWeightBounds`. -/
theorem HasGraphWeightBounds.κ_pos {G : WeightedDigraph V} {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (v : V) :
    0 < κ v :=
  pos_of_mul_pos_right (lt_of_lt_of_le (G.μ_pos v) (hG.2.2.2.2.2 v).2) hG.2.2.2.2.1.le

end WeightBounds

/-! ### Discrete Elliptic Operator `L_{γ,κ}^G` -/

section EllipticOperator

variable {V : Type u} {G : WeightedDigraph V}

/-- Bilinear form `(1/2) ∑' e, γ(e) (ℐᵀ φ)(e) (ℐᵀ ψ)(e) + ∑' v, κ(v) φ(v) ψ(v)` on `GraphW0 G`
(line 505). -/
def graphLaplacianBilinear [Fact G.IsLocallyFinite] (γ : G.edgeSet → ℝ) (κ : V → ℝ)
    (φ ψ : GraphW0 G) : ℝ :=
  (1 / 2 : ℝ) * ∑' e : G.edgeSet, γ e * w0DiffL2 G φ e * w0DiffL2 G ψ e +
    ∑' v : V, κ v * φ.1 v * ψ.1 v

/-- Definitional formula for `graphLaplacianBilinear`. -/
theorem graphLaplacianBilinear_def [Fact G.IsLocallyFinite] (γ : G.edgeSet → ℝ) (κ : V → ℝ)
    (φ ψ : GraphW0 G) :
    graphLaplacianBilinear γ κ φ ψ =
      (1 / 2 : ℝ) * ∑' e : G.edgeSet, γ e * w0DiffL2 G φ e * w0DiffL2 G ψ e +
        ∑' v : V, κ v * φ.1 v * ψ.1 v := by rfl

private lemma summable_edgeL2_mul_abs (f g : EdgeL2 G) :
    Summable (fun e : G.edgeSet ↦ G.ρ e * |f e| * |g e|) := by
  refine .of_nonneg_of_le (fun e ↦ by
      have := (G.ρ_pos e).le; have := abs_nonneg (f e); have := abs_nonneg (g e); positivity)
    (fun e ↦ ?_) ((weightedL2_summable_sq f).add (weightedL2_summable_sq g))
  have hρ := (G.ρ_pos e).le
  nlinarith [sq_nonneg (|f e| - |g e|), sq_abs (f e), sq_abs (g e)]

private lemma tsum_edgeL2_mul_abs_le (f g : EdgeL2 G) :
    ∑' e : G.edgeSet, G.ρ e * |f e| * |g e| ≤ ‖f‖ * ‖g‖ := by
  let af : EdgeL2 G := weightedL2OfFun G.ρ_pos (fun e ↦ |f e|)
    ((weightedL2_summable_sq f).congr fun e ↦ by rw [sq_abs])
  let ag : EdgeL2 G := weightedL2OfFun G.ρ_pos (fun e ↦ |g e|)
    ((weightedL2_summable_sq g).congr fun e ↦ by rw [sq_abs])
  have haf : ‖af‖ = ‖f‖ := by
    have hsq : ‖af‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [weightedL2_norm_sq_eq, weightedL2_norm_sq_eq]; congr 1; ext e; simp [af, sq_abs]
    nlinarith [norm_nonneg af, norm_nonneg f]
  have hag : ‖ag‖ = ‖g‖ := by
    have hsq : ‖ag‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [weightedL2_norm_sq_eq, weightedL2_norm_sq_eq]; congr 1; ext e; simp [ag, sq_abs]
    nlinarith [norm_nonneg ag, norm_nonneg g]
  have hinner : ∑' e : G.edgeSet, G.ρ e * |f e| * |g e| = inner ℝ af ag := by
    rw [weightedL2_inner_eq]; congr 1; ext e; simp [af, ag]
  rw [hinner, ← haf, ← hag]; exact real_inner_le_norm af ag

variable [Fact G.IsLocallyFinite]

/-- Summability of the edge sum in `graphLaplacianBilinear`. -/
theorem summable_graphLaplacianBilinear_edge {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ ψ : GraphW0 G) :
    Summable (fun e : G.edgeSet ↦ γ e * w0DiffL2 G φ e * w0DiffL2 G ψ e) := by
  refine Summable.of_norm_bounded
    ((summable_edgeL2_mul_abs (w0DiffL2 G φ) (w0DiffL2 G ψ)).mul_left αGammaHigh) fun e ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hG.γ_pos e)]
  have hγe := (hG.2.2.1 e).2; have ha := abs_nonneg (w0DiffL2 G φ e)
  have hb := abs_nonneg (w0DiffL2 G ψ e)
  calc γ e * |w0DiffL2 G φ e| * |w0DiffL2 G ψ e|
      ≤ (αGammaHigh * G.ρ e) * |w0DiffL2 G φ e| * |w0DiffL2 G ψ e| := by gcongr
    _ = αGammaHigh * (G.ρ e * |w0DiffL2 G φ e| * |w0DiffL2 G ψ e|) := by ring

/-- Summability of the vertex sum in `graphLaplacianBilinear`. -/
theorem summable_graphLaplacianBilinear_vertex {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ ψ : GraphW0 G) :
    Summable (fun v : V ↦ κ v * φ.1 v * ψ.1 v) := by
  refine Summable.of_norm_bounded
    ((summable_weightedL2_mul_abs G (w0ToVertexL2 G φ) (w0ToVertexL2 G ψ)).mul_left αMuLow⁻¹)
    fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hG.κ_pos v)]
  have hκv := (hG.toInv.2.2.2.2.2 v).2; have ha := abs_nonneg (φ.1 v); have hb := abs_nonneg (ψ.1 v)
  calc κ v * |φ.1 v| * |ψ.1 v|
      ≤ (αMuLow⁻¹ * G.μ v) * |φ.1 v| * |ψ.1 v| := by gcongr
    _ = αMuLow⁻¹ * (G.μ v * |w0ToVertexL2 G φ v| * |w0ToVertexL2 G ψ v|) := by
        simp only [graphW1p0ToVertexLp_apply]; ring

/-- Symmetry of `graphLaplacianBilinear`. -/
theorem graphLaplacianBilinear_symm (γ : G.edgeSet → ℝ) (κ : V → ℝ) (φ ψ : GraphW0 G) :
    graphLaplacianBilinear γ κ φ ψ = graphLaplacianBilinear γ κ ψ φ := by
  simp only [graphLaplacianBilinear_def]; congr 1
  · congr 2; ext e; ring
  · congr 1; ext v; ring

/-- Left additivity of `graphLaplacianBilinear`. -/
theorem graphLaplacianBilinear_add_left {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (φ₁ φ₂ ψ : GraphW0 G) :
    graphLaplacianBilinear γ κ (φ₁ + φ₂) ψ =
      graphLaplacianBilinear γ κ φ₁ ψ + graphLaplacianBilinear γ κ φ₂ ψ := by
  simp only [graphLaplacianBilinear_def]
  have he : (fun e : G.edgeSet ↦ γ e * w0DiffL2 G (φ₁ + φ₂) e * w0DiffL2 G ψ e) =
      fun e ↦ γ e * w0DiffL2 G φ₁ e * w0DiffL2 G ψ e + γ e * w0DiffL2 G φ₂ e * w0DiffL2 G ψ e := by
    ext e; simp only [map_add, WeightedLp.add_apply]; ring
  have hv : (fun v : V ↦ κ v * (φ₁ + φ₂).1 v * ψ.1 v) =
      fun v ↦ κ v * φ₁.1 v * ψ.1 v + κ v * φ₂.1 v * ψ.1 v := by
    ext v
    have hval : (φ₁ + φ₂).1 v = φ₁.1 v + φ₂.1 v := by
      rw [← graphW1p0ToVertexLp_apply, map_add, WeightedLp.add_apply, graphW1p0ToVertexLp_apply,
        graphW1p0ToVertexLp_apply]
    rw [hval]; ring
  rw [he, hv, (summable_graphLaplacianBilinear_edge hG φ₁ ψ).tsum_add
      (summable_graphLaplacianBilinear_edge hG φ₂ ψ),
    (summable_graphLaplacianBilinear_vertex hG φ₁ ψ).tsum_add
      (summable_graphLaplacianBilinear_vertex hG φ₂ ψ)]; ring

/-- Left homogeneity of `graphLaplacianBilinear`. -/
theorem graphLaplacianBilinear_smul_left (γ : G.edgeSet → ℝ) (κ : V → ℝ) (c : ℝ)
    (φ ψ : GraphW0 G) :
    graphLaplacianBilinear γ κ (c • φ) ψ = c * graphLaplacianBilinear γ κ φ ψ := by
  simp only [graphLaplacianBilinear_def]
  have he : (fun e : G.edgeSet ↦ γ e * w0DiffL2 G (c • φ) e * w0DiffL2 G ψ e) =
      fun e ↦ c * (γ e * w0DiffL2 G φ e * w0DiffL2 G ψ e) := by
    ext e; simp only [map_smul, WeightedLp.smul_apply]; ring
  have hv : (fun v : V ↦ κ v * (c • φ).1 v * ψ.1 v) =
      fun v ↦ c * (κ v * φ.1 v * ψ.1 v) := by
    ext v
    have hval : (c • φ).1 v = c * φ.1 v := by
      rw [← graphW1p0ToVertexLp_apply, (w0ToVertexL2 G).map_smul, WeightedLp.smul_apply,
        graphW1p0ToVertexLp_apply]
    rw [hval]; ring
  rw [he, hv, tsum_mul_left, tsum_mul_left]; ring

/-- Right homogeneity of `graphLaplacianBilinear`. -/
theorem graphLaplacianBilinear_smul_right (γ : G.edgeSet → ℝ) (κ : V → ℝ) (c : ℝ)
    (φ ψ : GraphW0 G) :
    graphLaplacianBilinear γ κ φ (c • ψ) = c * graphLaplacianBilinear γ κ φ ψ := by
  rw [graphLaplacianBilinear_symm, graphLaplacianBilinear_smul_left, graphLaplacianBilinear_symm]

/-- Coercivity (``, line 511) under `HasGraphWeightBounds` with the true constant
`min (αGammaLow / 2) αMuHigh⁻¹`. -/
theorem coercive_graphLaplacianBilinear {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ : GraphW0 G) :
    min (αGammaLow / 2) αMuHigh⁻¹ * ‖φ‖ ^ 2 ≤ graphLaplacianBilinear γ κ φ φ := by
  have h_edge : (αGammaLow / 2) * ‖w0DiffL2 G φ‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑' e : G.edgeSet, γ e * w0DiffL2 G φ e * w0DiffL2 G φ e := by
    rw [weightedL2_norm_sq_eq, ← tsum_mul_left]
    have hle := Summable.tsum_le_tsum (fun e ↦ ?_)
      ((weightedL2_summable_sq (w0DiffL2 G φ)).mul_left (αGammaLow / 2))
      ((summable_graphLaplacianBilinear_edge hG φ φ).mul_left (1 / 2))
    · simpa only [tsum_mul_left] using hle
    · have hγe := (hG.2.2.1 e).1; have hsq : 0 ≤ (w0DiffL2 G φ e) ^ 2 := sq_nonneg _; nlinarith
  have h_vert : αMuHigh⁻¹ * ‖w0ToVertexL2 G φ‖ ^ 2 ≤ ∑' v : V, κ v * φ.1 v * φ.1 v := by
    rw [weightedL2_norm_sq_eq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun v ↦ ?_)
      ((weightedL2_summable_sq (w0ToVertexL2 G φ)).mul_left αMuHigh⁻¹)
      (summable_graphLaplacianBilinear_vertex hG φ φ)
    have hκv := (hG.toInv.2.2.2.2.2 v).1; have hsq : 0 ≤ (φ.1 v) ^ 2 := sq_nonneg _
    simp only [graphW1p0ToVertexLp_apply]; nlinarith
  rw [w0_norm_sq_eq, graphLaplacianBilinear_def]
  have h1 := mul_le_mul_of_nonneg_right (min_le_right (αGammaLow / 2) αMuHigh⁻¹)
    (sq_nonneg ‖w0ToVertexL2 G φ‖)
  have h2 := mul_le_mul_of_nonneg_right (min_le_left (αGammaLow / 2) αMuHigh⁻¹)
    (sq_nonneg ‖w0DiffL2 G φ‖)
  linarith

/-- Coercivity (``, line 511) under `HasGraphWeightBoundsInv` with the paper's
constant `min (αGammaLow / 2) αMuLow`. -/
theorem coercive_graphLaplacianBilinear_of_inv {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ : GraphW0 G) :
    min (αGammaLow / 2) αMuLow * ‖φ‖ ^ 2 ≤ graphLaplacianBilinear γ κ φ φ := by
  simpa only [inv_inv] using coercive_graphLaplacianBilinear hG.toBounds φ

/-- Boundedness (``, line 517) under `HasGraphWeightBounds` with the true constant
`max (αGammaHigh / 2) αMuLow⁻¹`. -/
theorem abs_graphLaplacianBilinear_le {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ ψ : GraphW0 G) :
    |graphLaplacianBilinear γ κ φ ψ| ≤ max (αGammaHigh / 2) αMuLow⁻¹ * ‖φ‖ * ‖ψ‖ := by
  set C : ℝ := max (αGammaHigh / 2) αMuLow⁻¹
  have hC_nn : 0 ≤ C := le_trans (div_nonneg hG.2.1.le (by norm_num)) (le_max_left _ _)
  have h_edge : |(1 / 2 : ℝ) * ∑' e : G.edgeSet, γ e * w0DiffL2 G φ e * w0DiffL2 G ψ e| ≤
      (αGammaHigh / 2) * (‖w0DiffL2 G φ‖ * ‖w0DiffL2 G ψ‖) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hsum_abs : |∑' e : G.edgeSet, γ e * w0DiffL2 G φ e * w0DiffL2 G ψ e| ≤
        αGammaHigh * (‖w0DiffL2 G φ‖ * ‖w0DiffL2 G ψ‖) := by
      refine (norm_tsum_le_tsum_norm (summable_graphLaplacianBilinear_edge hG φ ψ).norm).trans ?_
      have hle := Summable.tsum_le_tsum (fun e ↦ ?_)
        (summable_graphLaplacianBilinear_edge hG φ ψ).norm
        ((summable_edgeL2_mul_abs (w0DiffL2 G φ) (w0DiffL2 G ψ)).mul_left αGammaHigh)
      · rw [tsum_mul_left] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left
          (tsum_edgeL2_mul_abs_le (w0DiffL2 G φ) (w0DiffL2 G ψ)) hG.2.1.le)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hG.γ_pos e)]
        have hγe := (hG.2.2.1 e).2; have ha := abs_nonneg (w0DiffL2 G φ e)
        have hb := abs_nonneg (w0DiffL2 G ψ e)
        calc γ e * |w0DiffL2 G φ e| * |w0DiffL2 G ψ e|
            ≤ (αGammaHigh * G.ρ e) * |w0DiffL2 G φ e| * |w0DiffL2 G ψ e| := by gcongr
          _ = αGammaHigh * (G.ρ e * |w0DiffL2 G φ e| * |w0DiffL2 G ψ e|) := by ring
    linarith
  have h_vert : |∑' v : V, κ v * φ.1 v * ψ.1 v| ≤
      αMuLow⁻¹ * (‖w0ToVertexL2 G φ‖ * ‖w0ToVertexL2 G ψ‖) := by
    refine (norm_tsum_le_tsum_norm (summable_graphLaplacianBilinear_vertex hG φ ψ).norm).trans ?_
    have hle := Summable.tsum_le_tsum (fun v ↦ ?_)
      (summable_graphLaplacianBilinear_vertex hG φ ψ).norm
      ((summable_weightedL2_mul_abs G (w0ToVertexL2 G φ) (w0ToVertexL2 G ψ)).mul_left αMuLow⁻¹)
    · rw [tsum_mul_left] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left
        (tsum_weightedL2_mul_abs_le G (w0ToVertexL2 G φ) (w0ToVertexL2 G ψ))
        (inv_nonneg.mpr hG.2.2.2.1.le))
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hG.κ_pos v)]
      have hκv := (hG.toInv.2.2.2.2.2 v).2; have ha := abs_nonneg (φ.1 v)
      have hb := abs_nonneg (ψ.1 v)
      calc κ v * |φ.1 v| * |ψ.1 v|
          ≤ (αMuLow⁻¹ * G.μ v) * |φ.1 v| * |ψ.1 v| := by gcongr
        _ = αMuLow⁻¹ * (G.μ v * |w0ToVertexL2 G φ v| * |w0ToVertexL2 G ψ v|) := by
            simp only [graphW1p0ToVertexLp_apply]; ring
  have hcs : ‖w0DiffL2 G φ‖ * ‖w0DiffL2 G ψ‖ + ‖w0ToVertexL2 G φ‖ * ‖w0ToVertexL2 G ψ‖ ≤
      ‖φ‖ * ‖ψ‖ := by
    have hφ := w0_norm_sq_eq G φ; have hψ := w0_norm_sq_eq G ψ
    have hsq : (‖w0DiffL2 G φ‖ * ‖w0DiffL2 G ψ‖ + ‖w0ToVertexL2 G φ‖ * ‖w0ToVertexL2 G ψ‖) ^ 2 ≤
        (‖φ‖ * ‖ψ‖) ^ 2 := by
      nlinarith [sq_nonneg (‖w0DiffL2 G φ‖ * ‖w0ToVertexL2 G ψ‖ -
        ‖w0ToVertexL2 G φ‖ * ‖w0DiffL2 G ψ‖)]
    have hnonneg :
        0 ≤ ‖w0DiffL2 G φ‖ * ‖w0DiffL2 G ψ‖ + ‖w0ToVertexL2 G φ‖ * ‖w0ToVertexL2 G ψ‖ := by
      positivity
    have hprod_nn : 0 ≤ ‖φ‖ * ‖ψ‖ := by positivity
    nlinarith
  have hC1 := le_max_left (αGammaHigh / 2) αMuLow⁻¹
  have hC2 := le_max_right (αGammaHigh / 2) αMuLow⁻¹
  calc |graphLaplacianBilinear γ κ φ ψ|
      ≤ |(1 / 2 : ℝ) * ∑' e : G.edgeSet, γ e * w0DiffL2 G φ e * w0DiffL2 G ψ e| +
          |∑' v : V, κ v * φ.1 v * ψ.1 v| := abs_add_le _ _
    _ ≤ (αGammaHigh / 2) * (‖w0DiffL2 G φ‖ * ‖w0DiffL2 G ψ‖) +
          αMuLow⁻¹ * (‖w0ToVertexL2 G φ‖ * ‖w0ToVertexL2 G ψ‖) := add_le_add h_edge h_vert
    _ ≤ C * (‖w0DiffL2 G φ‖ * ‖w0DiffL2 G ψ‖) +
          C * (‖w0ToVertexL2 G φ‖ * ‖w0ToVertexL2 G ψ‖) := by gcongr
    _ ≤ C * (‖φ‖ * ‖ψ‖) := by nlinarith [mul_le_mul_of_nonneg_left hcs hC_nn]
    _ = C * ‖φ‖ * ‖ψ‖ := by ring

/-- Boundedness (``, line 517) under `HasGraphWeightBoundsInv` with the paper's
constant `max (αGammaHigh / 2) αMuHigh`. -/
theorem abs_graphLaplacianBilinear_le_of_inv {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ ψ : GraphW0 G) :
    |graphLaplacianBilinear γ κ φ ψ| ≤ max (αGammaHigh / 2) αMuHigh * ‖φ‖ * ‖ψ‖ := by
  simpa only [inv_inv] using abs_graphLaplacianBilinear_le hG.toBounds φ ψ

private def graphLaplacianDualRow {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ : GraphW0 G) :
    StrongDual ℝ (GraphW0 G) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ graphLaplacianBilinear γ κ φ ψ
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [graphLaplacianBilinear_symm, graphLaplacianBilinear_add_left hG,
          graphLaplacianBilinear_symm γ κ ψ₁, graphLaplacianBilinear_symm γ κ ψ₂]
      map_smul' := fun c ψ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [graphLaplacianBilinear_symm, graphLaplacianBilinear_smul_left,
          graphLaplacianBilinear_symm] }
    (max (αGammaHigh / 2) αMuLow⁻¹ * ‖φ‖)
    fun ψ ↦ by rw [Real.norm_eq_abs]; exact abs_graphLaplacianBilinear_le hG φ ψ

/-- Continuous dual operator `L_{γ,κ}^G : GraphW0 G →L[ℝ] StrongDual ℝ (GraphW0 G)`. -/
def graphLaplacianDualOp {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) :
    GraphW0 G →L[ℝ] StrongDual ℝ (GraphW0 G) :=
  LinearMap.mkContinuous
    { toFun := graphLaplacianDualRow hG
      map_add' := fun φ₁ φ₂ ↦ ContinuousLinearMap.ext fun ψ ↦
        graphLaplacianBilinear_add_left hG φ₁ φ₂ ψ
      map_smul' := fun c φ ↦ ContinuousLinearMap.ext fun ψ ↦
        graphLaplacianBilinear_smul_left γ κ c φ ψ }
    (max (αGammaHigh / 2) αMuLow⁻¹)
    fun φ ↦ LinearMap.mkContinuous_norm_le _
      (mul_nonneg (le_trans (div_nonneg hG.2.1.le (by norm_num))
        (le_max_left (αGammaHigh / 2) αMuLow⁻¹)) (norm_nonneg φ))
      (fun ψ ↦ by rw [Real.norm_eq_abs]; exact abs_graphLaplacianBilinear_le hG φ ψ)

@[simp] theorem graphLaplacianDualOp_apply {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ ψ : GraphW0 G) :
    graphLaplacianDualOp hG φ ψ = graphLaplacianBilinear γ κ φ ψ := by
  rfl

/-- Hilbert-space elliptic operator `L_{γ,κ}^G : GraphW0 G →L[ℝ] GraphW0 G` via Riesz
representation `InnerProductSpace.toDual ℝ (GraphW0 G)`. -/
def graphLaplacianOp {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) :
    GraphW0 G →L[ℝ] GraphW0 G :=
  ((InnerProductSpace.toDual ℝ (GraphW0 G)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (graphLaplacianDualOp hG)

theorem inner_graphLaplacianOp_eq {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ ψ : GraphW0 G) :
    ⟪graphLaplacianOp hG φ, ψ⟫ = graphLaplacianBilinear γ κ φ ψ := by
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
  simp [graphLaplacianOp]

/-- Strong monotonicity of `graphLaplacianDualOp` under `HasGraphWeightBounds` (line 512). -/
theorem strongMonotone_graphLaplacianDualOp {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) (φ₁ φ₂ : GraphW0 G) :
    min (αGammaLow / 2) αMuHigh⁻¹ * ‖φ₁ - φ₂‖ ^ 2 ≤
      (graphLaplacianDualOp hG φ₁ - graphLaplacianDualOp hG φ₂) (φ₁ - φ₂) := by
  rw [← (graphLaplacianDualOp hG).map_sub, graphLaplacianDualOp_apply]
  exact coercive_graphLaplacianBilinear hG (φ₁ - φ₂)

/-- Pointwise formula `(L_{γ,κ}^G φ)(v)` (line 461). -/
def graphLaplacianPointwise (γ : G.edgeSet → ℝ) (κ : V → ℝ) (φ : GraphW0 G) (v : V) : ℝ :=
  (G.μ v)⁻¹ * ∑' e : {e : G.edgeSet // e.1.1 = v}, γ e.1 * (φ.1 v - φ.1 e.1.1.2) +
    (κ v / G.μ v) * φ.1 v

/-- Definitional formula for `graphLaplacianPointwise`. -/
theorem graphLaplacianPointwise_def (γ : G.edgeSet → ℝ) (κ : V → ℝ) (φ : GraphW0 G) (v : V) :
    graphLaplacianPointwise γ κ φ v =
      (G.μ v)⁻¹ * ∑' e : {e : G.edgeSet // e.1.1 = v}, γ e.1 * (φ.1 v - φ.1 e.1.1.2) +
        (κ v / G.μ v) * φ.1 v := by rfl

private lemma summable_outgoing_edge_term {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (φ : GraphW0 G) (v : V) :
    Summable (fun e : {e : G.edgeSet // e.1.1 = v} ↦ γ e.1 * (φ.1 v - φ.1 e.1.1.2)) := by
  have hout : Summable (fun e : {e : G.edgeSet // e.1.1 = v} ↦ G.ρ e.1) :=
    ((Fact.out : G.IsLocallyFinite).1 v).subtype (fun e : G.edgeSet ↦ e.1.1 = v) |>.congr
      fun e ↦ by simp [etaPlus_of_eq e.2]
  have hsq : Summable (fun e : {e : G.edgeSet // e.1.1 = v} ↦
      G.ρ e.1 * (w0DiffL2 G φ e.1) ^ 2) :=
    (weightedL2_summable_sq (w0DiffL2 G φ)).subtype _
  refine Summable.of_norm_bounded ((hout.add hsq).mul_left αGammaHigh) fun e ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hG.γ_pos e.1)]
  have hdiff : |φ.1 v - φ.1 e.1.1.2| = |w0DiffL2 G φ e.1| := by
    have hev : e.1.1.1 = v := e.2
    rw [w0DiffL2_apply, diffOp_apply, abs_sub_comm, hev]
  have hγe := (hG.2.2.1 e.1).2; have hρ := (G.ρ_pos e.1).le
  have ha := abs_nonneg (w0DiffL2 G φ e.1)
  have hquad : |w0DiffL2 G φ e.1| ≤ 1 + (w0DiffL2 G φ e.1) ^ 2 := by
    nlinarith [sq_nonneg (|w0DiffL2 G φ e.1| - 1), sq_abs (w0DiffL2 G φ e.1)]
  have hαH : 0 ≤ αGammaHigh := hG.2.1.le
  calc γ e.1 * |φ.1 v - φ.1 e.1.1.2|
      ≤ (αGammaHigh * G.ρ e.1) * |w0DiffL2 G φ e.1| := by rw [hdiff]; gcongr
    _ ≤ (αGammaHigh * G.ρ e.1) * (1 + (w0DiffL2 G φ e.1) ^ 2) := by gcongr
    _ = αGammaHigh * (G.ρ e.1 + G.ρ e.1 * (w0DiffL2 G φ e.1) ^ 2) := by ring

/-- Discrete Green identity pairing `graphLaplacianPointwise` against `ψ = finsuppToW0 G η`
when `G.IsSymmetricEdges` and `IsSymmetricEdgeWeight G γ` hold (lines 503–505). -/
theorem graphLaplacianPointwise_tsum_eq_bilinear (hsymm : G.IsSymmetricEdges)
    {γ : G.edgeSet → ℝ} (hγ_symm : IsSymmetricEdgeWeight G γ) {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (φ : GraphW0 G) (η : V →₀ ℝ) :
    ∑' v : V, G.μ v * graphLaplacianPointwise γ κ φ v * (finsuppToW0 G η).1 v =
      graphLaplacianBilinear γ κ φ (finsuppToW0 G η) := by
  classical
  let ψ : GraphW0 G := finsuppToW0 G η
  have hμ_ne (v : V) : G.μ v ≠ 0 := (G.μ_pos v).ne'
  have hterm_v (v : V) : G.μ v * graphLaplacianPointwise γ κ φ v * (finsuppToW0 G η).1 v =
      (∑' e : {e : G.edgeSet // e.1.1 = v}, γ e.1 * (φ.1 v - φ.1 e.1.1.2) * η v) +
        κ v * φ.1 v * (finsuppToW0 G η).1 v := by
    rw [graphLaplacianPointwise_def, finsuppToW0_apply]
    have hmul : G.μ v * ((G.μ v)⁻¹ * ∑' e : {e : G.edgeSet // e.1.1 = v},
        γ e.1 * (φ.1 v - φ.1 e.1.1.2)) =
        ∑' e : {e : G.edgeSet // e.1.1 = v}, γ e.1 * (φ.1 v - φ.1 e.1.1.2) := by
      rw [← mul_assoc, mul_inv_cancel₀ (hμ_ne v), one_mul]
    have hκ : G.μ v * ((κ v / G.μ v) * φ.1 v) = κ v * φ.1 v := by
      rw [← mul_assoc, mul_div_cancel₀ _ (hμ_ne v)]
    calc G.μ v * ((G.μ v)⁻¹ * (∑' e : {e : G.edgeSet // e.1.1 = v},
            γ e.1 * (φ.1 v - φ.1 e.1.1.2)) + (κ v / G.μ v) * φ.1 v) * η v
        = ((G.μ v * ((G.μ v)⁻¹ * ∑' e : {e : G.edgeSet // e.1.1 = v},
            γ e.1 * (φ.1 v - φ.1 e.1.1.2))) + G.μ v * ((κ v / G.μ v) * φ.1 v)) * η v := by ring
      _ = (∑' e : {e : G.edgeSet // e.1.1 = v}, γ e.1 * (φ.1 v - φ.1 e.1.1.2)) * η v +
            κ v * φ.1 v * η v := by rw [hmul, hκ]; ring
      _ = (∑' e : {e : G.edgeSet // e.1.1 = v}, γ e.1 * (φ.1 v - φ.1 e.1.1.2) * η v) +
            κ v * φ.1 v * η v := by rw [← tsum_mul_right]
  simp_rw [hterm_v]
  have hs1 : Summable (fun v : V ↦ ∑' e : {e : G.edgeSet // e.1.1 = v},
      γ e.1 * (φ.1 v - φ.1 e.1.1.2) * η v) :=
    summable_of_ne_finset_zero (s := η.support) fun v hv ↦ by
      simp [Finsupp.notMem_support_iff.mp hv]
  rw [hs1.tsum_add (summable_graphLaplacianBilinear_vertex hG φ ψ),
    graphLaplacianBilinear_def,
    tsum_eq_sum (s := η.support) fun v hv ↦ by
      simp [Finsupp.notMem_support_iff.mp hv]]
  suffices h_edge : (∑ v ∈ η.support,
      ∑' e : {e : G.edgeSet // e.1.1 = v}, γ e.1 * (φ.1 v - φ.1 e.1.1.2) * η v) =
      (1 / 2 : ℝ) * ∑' e : G.edgeSet, γ e * w0DiffL2 G φ e * w0DiffL2 G (finsuppToW0 G η) e by
    rw [h_edge, add_comm]
  have hsub_ind (v : V) :
      (∑' e : {e : G.edgeSet // e.1.1 = v}, γ e.1 * (φ.1 v - φ.1 e.1.1.2) * η v) =
        ∑' e : G.edgeSet, {e : G.edgeSet | e.1.1 = v}.indicator
          (fun e ↦ γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1) e := by
    have h_eq : (∑' e : {e : G.edgeSet // e.1.1 = v}, γ e.1 * (φ.1 v - φ.1 e.1.1.2) * η v) =
        ∑' e : {e : G.edgeSet | e.1.1 = v}, γ e.1 * (φ.1 e.1.1.1 - φ.1 e.1.1.2) * η e.1.1.1 := by
      refine tsum_congr fun e ↦ ?_
      have hev : e.1.1.1 = v := e.2
      simp [hev]
    rw [h_eq]
    exact tsum_subtype {e : G.edgeSet | e.1.1 = v}
      (fun e ↦ γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1)
  have hsum_ind (v : V) : Summable (fun e : G.edgeSet ↦
      {e : G.edgeSet | e.1.1 = v}.indicator
        (fun e ↦ γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1) e) :=
    summable_subtype_iff_indicator.mp
      (((summable_outgoing_edge_term hG φ v).mul_right (η v)).congr fun e ↦ by
        simp [show e.1.1.1 = v from e.2])
  have hpt_eq (e : G.edgeSet) : (∑ v ∈ η.support,
      {e : G.edgeSet | e.1.1 = v}.indicator
        (fun e ↦ γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1) e) =
      γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1 := by
    by_cases he : e.1.1 ∈ η.support
    · rw [Finset.sum_eq_single e.1.1]
      · simp
      · intro v _ hv; simp [Set.indicator_of_notMem, Ne.symm hv]
      · intro hnot; exact absurd he hnot
    · have h0 : η e.1.1 = 0 := Finsupp.notMem_support_iff.mp he
      rw [Finset.sum_eq_zero fun v hv ↦ by
        simp [Set.indicator_of_notMem, show e.1.1 ≠ v from fun h ↦ he (h ▸ hv)], h0, mul_zero]
  have hs_dir1 : Summable (fun e : G.edgeSet ↦ γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1) :=
    (summable_sum fun v _ ↦ hsum_ind v).congr hpt_eq
  have hsum_eq_ind : (∑ v ∈ η.support,
      ∑' e : {e : G.edgeSet // e.1.1 = v}, γ e.1 * (φ.1 v - φ.1 e.1.1.2) * η v) =
      ∑ v ∈ η.support, ∑' e : G.edgeSet, {e : G.edgeSet | e.1.1 = v}.indicator
        (fun e ↦ γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1) e :=
    Finset.sum_congr rfl fun v _ ↦ hsub_ind v
  rw [hsum_eq_ind, ← Summable.tsum_finsetSum (s := η.support) fun v _ ↦ hsum_ind v]
  rw [show (∑' e : G.edgeSet, ∑ v ∈ η.support,
      {e : G.edgeSet | e.1.1 = v}.indicator
        (fun e ↦ γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1) e) =
      ∑' e : G.edgeSet, γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1 from by
    congr 1; ext e; exact hpt_eq e]
  let swapEdge : G.edgeSet ≃ G.edgeSet :=
    { toFun := fun e ↦ ⟨(e.1.2, e.1.1), (hsymm e.1.1 e.1.2).mp e.2⟩
      invFun := fun e ↦ ⟨(e.1.2, e.1.1), (hsymm e.1.1 e.1.2).mp e.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have htsum_swap : (∑' e : G.edgeSet, γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1) =
      ∑' e : G.edgeSet, γ e * (φ.1 e.1.2 - φ.1 e.1.1) * η e.1.2 := by
    calc (∑' e : G.edgeSet, γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1)
        = ∑' e : G.edgeSet, γ (swapEdge e) * (φ.1 (swapEdge e).1.1 - φ.1 (swapEdge e).1.2) *
            η (swapEdge e).1.1 := (swapEdge.tsum_eq _).symm
      _ = ∑' e : G.edgeSet, γ e * (φ.1 e.1.2 - φ.1 e.1.1) * η e.1.2 := by
          congr 1; ext e; have hγeq : γ (swapEdge e) = γ e := hγ_symm _ e.2
          rw [hγeq]; dsimp [swapEdge]
  have hs_dir2 : Summable (fun e : G.edgeSet ↦ γ e * (φ.1 e.1.2 - φ.1 e.1.1) * η e.1.2) := by
    refine (hs_dir1.comp_injective swapEdge.injective).congr fun e ↦ ?_
    have hγeq : γ (swapEdge e) = γ e := hγ_symm _ e.2
    change γ (swapEdge e) * (φ.1 (swapEdge e).1.1 - φ.1 (swapEdge e).1.2) * η (swapEdge e).1.1 = _
    rw [hγeq]; dsimp [swapEdge]
  have havg : ∑' e : G.edgeSet, γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1 =
      (1 / 2 : ℝ) * ∑' e : G.edgeSet,
        (γ e * (φ.1 e.1.1 - φ.1 e.1.2) * η e.1.1 + γ e * (φ.1 e.1.2 - φ.1 e.1.1) * η e.1.2) := by
    rw [hs_dir1.tsum_add hs_dir2]; linarith
  rw [havg]; congr 2; ext e; simp only [w0DiffL2_apply, diffOp_apply, finsuppToW0_apply]; ring

end EllipticOperator

/-! ### Elliptic Inclusion and Weak Solutions (Definition 4.1) -/

section ProblemFormulations

variable {V : Type u} {G : WeightedDigraph V} [Fact G.IsLocallyFinite]

/-- Solution predicate for the elliptic inclusion `\eqref{prob0}` / `\eqref{prob1}` (lines
466–478): `L_{γ,κ}^G φ + ξ = f` for some `ξ ∈ ∂(J ∘ w0ToVertexL2 G)(φ)`. -/
def IsEllipticInclusionSol {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (j : ℝ → ℝ) (f : StrongDual ℝ (GraphW0 G)) (φ : GraphW0 G) : Prop :=
  ∃ ξ ∈ TauCeti.clarkeSubdiff (fun u : GraphW0 G ↦ sumFunctional G j (w0ToVertexL2 G u)) φ,
    graphLaplacianDualOp hG φ + ξ = f

/-- Definitional unfolding of `IsEllipticInclusionSol`. -/
theorem isEllipticInclusionSol_def {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (j : ℝ → ℝ) (f : StrongDual ℝ (GraphW0 G)) (φ : GraphW0 G) :
    IsEllipticInclusionSol hG j f φ ↔
      ∃ ξ ∈ TauCeti.clarkeSubdiff (fun u : GraphW0 G ↦ sumFunctional G j (w0ToVertexL2 G u)) φ,
        graphLaplacianDualOp hG φ + ξ = f := by rfl

/-- Weak solution predicate `\eqref{prob3}` / Definition 4.1 (lines 482–492). -/
def IsEllipticWeakSol (γ : G.edgeSet → ℝ) (κ : V → ℝ) (j : ℝ → ℝ)
    (f : StrongDual ℝ (GraphW0 G)) (φ : GraphW0 G) : Prop :=
  ∀ ψ : GraphW0 G,
    f (ψ - φ) ≤ graphLaplacianBilinear γ κ φ (ψ - φ) +
      ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ.1 v) (ψ.1 v - φ.1 v)

/-- Definitional unfolding of `IsEllipticWeakSol`. -/
theorem isEllipticWeakSol_def (γ : G.edgeSet → ℝ) (κ : V → ℝ) (j : ℝ → ℝ)
    (f : StrongDual ℝ (GraphW0 G)) (φ : GraphW0 G) :
    IsEllipticWeakSol γ κ j f φ ↔
      ∀ ψ : GraphW0 G,
        f (ψ - φ) ≤ graphLaplacianBilinear γ κ φ (ψ - φ) +
          ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ.1 v) (ψ.1 v - φ.1 v) := by rfl

/-- Every elliptic inclusion solution `\eqref{prob0}` is an elliptic weak solution `\eqref{prob3}`
(line 485). -/
theorem isEllipticWeakSol_of_isEllipticInclusionSol (hμ : G.HasFiniteVertexMeasure)
    {j : ℝ → ℝ} {α_j : ℝ} (hj : HasSublinearClarkeGrowth j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    {f : StrongDual ℝ (GraphW0 G)} {φ : GraphW0 G}
    (hsol : IsEllipticInclusionSol hG j f φ) :
    IsEllipticWeakSol γ κ j f φ := by
  obtain ⟨ξ, hξ, heq⟩ := hsol; intro ψ
  have hf_eq : f (ψ - φ) = graphLaplacianBilinear γ κ φ (ψ - φ) + ξ (ψ - φ) := by
    rw [← heq, add_apply, graphLaplacianDualOp_apply]
  have hsub_v : ∀ v : V, w0ToVertexL2 G (ψ - φ) v = ψ.1 v - φ.1 v := fun v ↦ by
    rw [(w0ToVertexL2 G).map_sub, WeightedLp.sub_apply, graphW1p0ToVertexLp_apply,
      graphW1p0ToVertexLp_apply]
  have hdir_le := (clarkeDirDeriv_comp_continuousLinearMap_le (locallyLipschitz_sumFunctional hμ hj)
    (w0ToVertexL2 G) φ (ψ - φ)).trans
    (clarkeDirDeriv_sumFunctional_le hμ hj (w0ToVertexL2 G φ) (w0ToVertexL2 G (ψ - φ)))
  have hdir_eq : (∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (w0ToVertexL2 G φ v)
      (w0ToVertexL2 G (ψ - φ) v)) =
      ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ.1 v) (ψ.1 v - φ.1 v) := by
    congr 1; ext v
    rw [graphW1p0ToVertexLp_apply, hsub_v v]
  rw [hdir_eq] at hdir_le
  have hξ_le : ξ (ψ - φ) ≤
      ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ.1 v) (ψ.1 v - φ.1 v) :=
    (hξ (ψ - φ)).trans hdir_le
  linarith

private lemma clarkeDirDeriv_comp_eq_of_isClarkeRegular {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {J : F → ℝ} (hJ_lip : LocallyLipschitz J) (hJ_reg : IsClarkeRegular J)
    (ι : E →L[ℝ] F) (u v : E) :
    TauCeti.clarkeDirDeriv (J ∘ ι) u v = TauCeti.clarkeDirDeriv J (ι u) (ι v) := by
  refine le_antisymm (clarkeDirDeriv_comp_continuousLinearMap_le hJ_lip ι u v) ?_
  have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hJ_reg (ι u) (ι v))
  have hd' : Tendsto (fun h : ℝ ↦ ((J ∘ ι) (u + h • v) - (J ∘ ι) u) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (TauCeti.clarkeDirDeriv J (ι u) (ι v))) :=
    hd.congr fun h ↦ by simp [slope_def_field, ι.map_add, ι.map_smul]
  have hJι_lip := locallyLipschitz_comp_continuousLinearMap hJ_lip ι
  rw [← hd'.limsup_eq, TauCeti.clarkeDirDeriv_def]
  exact Filter.limsup_le_limsup_of_le ((tendsto_const_nhds (x := u)).prodMk tendsto_id)
    hd'.isBoundedUnder_ge.isCoboundedUnder_le
    (TauCeti.isBoundedUnder_le_clarkeDirDeriv isOpen_univ hJι_lip.locallyLipschitzOn
      (mem_univ u) v)

/-- Equivalence of inclusion and weak solutions when `j` is Clarke regular (line 485). -/
theorem isEllipticInclusionSol_iff_isEllipticWeakSol_of_isClarkeRegular
    (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (hreg : IsClarkeRegular j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (f : StrongDual ℝ (GraphW0 G)) (φ : GraphW0 G) :
    IsEllipticInclusionSol hG j f φ ↔ IsEllipticWeakSol γ κ j f φ := by
  refine ⟨isEllipticWeakSol_of_isEllipticInclusionSol hμ hj hG, fun hweak ↦ ?_⟩
  obtain ⟨hJ_reg, hJ_eq⟩ := isClarkeRegular_sumFunctional_of_isClarkeRegular hμ hj hreg
  refine ⟨f - graphLaplacianDualOp hG φ, fun w ↦ ?_, add_sub_cancel _ _⟩
  have hw := hweak (φ + w); rw [add_sub_cancel_left] at hw
  have hdiff : ∀ v : V, (φ + w).1 v - φ.1 v = w.1 v := fun v ↦ by
    rw [← graphW1p0ToVertexLp_apply, (w0ToVertexL2 G).map_add, WeightedLp.add_apply,
      graphW1p0ToVertexLp_apply, graphW1p0ToVertexLp_apply]; ring
  have hsub : (f - graphLaplacianDualOp hG φ) w ≤
      ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ.1 v) (w.1 v) := by
    rw [sub_apply, graphLaplacianDualOp_apply]
    simp_rw [hdiff] at hw; linarith
  have hcomp : TauCeti.clarkeDirDeriv (fun u : GraphW0 G ↦ sumFunctional G j (w0ToVertexL2 G u))
      φ w = TauCeti.clarkeDirDeriv (sumFunctional G j) (w0ToVertexL2 G φ) (w0ToVertexL2 G w) :=
    clarkeDirDeriv_comp_eq_of_isClarkeRegular (locallyLipschitz_sumFunctional hμ hj) hJ_reg
      (w0ToVertexL2 G) φ w
  rw [hcomp, hJ_eq]
  simpa only [graphW1p0ToVertexLp_apply] using hsub

/-- Equivalence of inclusion and weak solutions when `-j` is Clarke regular (line 485). -/
theorem isEllipticInclusionSol_iff_isEllipticWeakSol_of_isClarkeRegular_neg
    (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (hreg_neg : IsClarkeRegular (-j))
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (f : StrongDual ℝ (GraphW0 G)) (φ : GraphW0 G) :
    IsEllipticInclusionSol hG j f φ ↔ IsEllipticWeakSol γ κ j f φ := by
  refine ⟨isEllipticWeakSol_of_isEllipticInclusionSol hμ hj hG, fun hweak ↦ ?_⟩
  have hj_neg := hasSublinearClarkeGrowth_neg hj
  have hJneg_reg := (isClarkeRegular_sumFunctional_of_isClarkeRegular hμ hj_neg hreg_neg).1
  have hsum_neg : sumFunctional G (-j) = -sumFunctional G j := by
    ext θ; simp [sumFunctional_def, tsum_neg]
  refine ⟨f - graphLaplacianDualOp hG φ, fun w ↦ ?_, add_sub_cancel _ _⟩
  have hw := hweak (φ + w); rw [add_sub_cancel_left] at hw
  have hdiff : ∀ v : V, (φ + w).1 v - φ.1 v = w.1 v := fun v ↦ by
    rw [← graphW1p0ToVertexLp_apply, (w0ToVertexL2 G).map_add, WeightedLp.add_apply,
      graphW1p0ToVertexLp_apply, graphW1p0ToVertexLp_apply]; ring
  have hsub : (f - graphLaplacianDualOp hG φ) w ≤
      ∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ.1 v) (w.1 v) := by
    rw [sub_apply, graphLaplacianDualOp_apply]
    simp_rw [hdiff] at hw; linarith
  have hchain : TauCeti.clarkeDirDeriv (fun u : GraphW0 G ↦ sumFunctional G j (w0ToVertexL2 G u))
      φ w = TauCeti.clarkeDirDeriv (sumFunctional G j) (w0ToVertexL2 G φ) (w0ToVertexL2 G w) := by
    have h1 := clarkeDirDeriv_comp_eq_of_isClarkeRegular (locallyLipschitz_sumFunctional hμ hj_neg)
      hJneg_reg (w0ToVertexL2 G) φ (-w)
    have hcomp_neg : sumFunctional G (-j) ∘ w0ToVertexL2 G =
        -(fun u : GraphW0 G ↦ sumFunctional G j (w0ToVertexL2 G u)) := by
      ext u; simp [hsum_neg]
    rw [hcomp_neg, hsum_neg, (w0ToVertexL2 G).map_neg, TauCeti.clarkeDirDeriv_neg_left,
      TauCeti.clarkeDirDeriv_neg_left, neg_neg, neg_neg] at h1
    exact h1
  rw [hchain, clarkeDirDeriv_sumFunctional_eq_of_isClarkeRegular_neg hμ hj hreg_neg]
  simpa only [graphW1p0ToVertexLp_apply] using hsub

end ProblemFormulations

/-! ### Existence of Elliptic Solutions (Theorem 4.2, ``) -/

section ExistenceTheorem

variable {V : Type u} {G : WeightedDigraph V} [Fact G.IsLocallyFinite]

/-- Multivalued operator `u ↦ {L_{γ,κ}^G u + ξ | ξ ∈ ∂(J ∘ w0ToVertexL2 G)(u)}` (lines 521–572). -/
def graphLaplacianAddClarkeSubdiff {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (j : ℝ → ℝ) : MultivaluedOp (GraphW0 G) := fun u ↦
  {graphLaplacianDualOp hG u + ξ |
    ξ ∈ TauCeti.clarkeSubdiff (fun w : GraphW0 G ↦ sumFunctional G j (w0ToVertexL2 G w)) u}

/-- Definitional unfolding of `graphLaplacianAddClarkeSubdiff`. -/
theorem graphLaplacianAddClarkeSubdiff_def {γ : G.edgeSet → ℝ} {κ : V → ℝ}
    {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (j : ℝ → ℝ) (u : GraphW0 G) :
    graphLaplacianAddClarkeSubdiff hG j u =
      {graphLaplacianDualOp hG u + ξ |
        ξ ∈ TauCeti.clarkeSubdiff
          (fun w : GraphW0 G ↦ sumFunctional G j (w0ToVertexL2 G w)) u} := by rfl

private lemma dual_norm_le_sharp_of_mem_clarkeSubdiff_comp (hμ : G.HasFiniteVertexMeasure)
    {j : ℝ → ℝ} {α_j : ℝ} (hj : HasSublinearClarkeGrowth j α_j) (u : GraphW0 G)
    {ξ : StrongDual ℝ (GraphW0 G)}
    (hξ : ξ ∈ TauCeti.clarkeSubdiff (fun w : GraphW0 G ↦ sumFunctional G j (w0ToVertexL2 G w)) u) :
    ‖ξ‖ ≤ α_j * (Real.sqrt (∑' v : V, G.μ v) + ‖u‖) := by
  obtain ⟨ζ, hζ, rfl⟩ := clarkeSubdiff_comp_continuousLinearMap_subset
    (locallyLipschitz_sumFunctional hμ hj) (w0ToVertexL2_injective G) u ξ hξ
  have hζ_norm := norm_le_sharp_of_mem_clarkeSubdiff hμ hj (w0ToVertexL2 G u) hζ
  have hα_nn := hj.1.le; have hu_le := norm_w0ToVertexL2_le G u
  calc ‖ζ.comp (w0ToVertexL2 G)‖
      ≤ ‖ζ‖ * ‖w0ToVertexL2 G‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖ζ‖ * 1 := mul_le_mul_of_nonneg_left (opNorm_w0ToVertexL2_le_one G) (norm_nonneg ζ)
    _ = ‖ζ‖ := mul_one _
    _ ≤ α_j * (Real.sqrt (∑' v : V, G.μ v) + ‖w0ToVertexL2 G u‖) := hζ_norm
    _ ≤ α_j * (Real.sqrt (∑' v : V, G.μ v) + ‖u‖) := by gcongr

/-- Boundedness of `graphLaplacianAddClarkeSubdiff hG j` on bounded subsets of `GraphW0 G`. -/
theorem isBoundedMultivaluedOp_graphLaplacianAddClarkeSubdiff (hμ : G.HasFiniteVertexMeasure)
    {j : ℝ → ℝ} {α_j : ℝ} (hj : HasSublinearClarkeGrowth j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) :
    IsBoundedMultivaluedOp (graphLaplacianAddClarkeSubdiff hG j) := by
  intro B hB; obtain ⟨R, hR⟩ := hB.exists_norm_le
  set R' : ℝ := max R 0; have hR'_nn : 0 ≤ R' := le_max_right R 0
  have hα_nn := hj.1.le
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr
    ⟨‖graphLaplacianDualOp hG‖ * R' + α_j * (Real.sqrt (∑' v : V, G.μ v) + R'), ?_⟩
  rintro η hη
  rcases Set.mem_iUnion₂.mp hη with ⟨u, hu, ξ, hξ, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hu_le : ‖u‖ ≤ R' := (hR u hu).trans (le_max_left R 0)
  have hL_le : ‖graphLaplacianDualOp hG u‖ ≤ ‖graphLaplacianDualOp hG‖ * R' :=
    ((graphLaplacianDualOp hG).le_opNorm u).trans (mul_le_mul_of_nonneg_left hu_le (norm_nonneg _))
  have hξ_le : ‖ξ‖ ≤ α_j * (Real.sqrt (∑' v : V, G.μ v) + R') :=
    (dual_norm_le_sharp_of_mem_clarkeSubdiff_comp hμ hj u hξ).trans (by gcongr)
  linarith [norm_add_le (graphLaplacianDualOp hG u) ξ]

/-- Sharp coercivity of `L_{γ,κ}^G + ∂J` under lowercase `α_j < min (αGammaLow / 2) αMuHigh⁻¹`. -/
theorem isCoerciveOp_graphLaplacianAddClarkeSubdiff_of_alpha_j (hμ : G.HasFiniteVertexMeasure)
    {j : ℝ → ℝ} {α_j : ℝ} (hj : HasSublinearClarkeGrowth j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : α_j < min (αGammaLow / 2) αMuHigh⁻¹) :
    IsCoerciveOp (graphLaplacianAddClarkeSubdiff hG j) := by
  set c₀ : ℝ := min (αGammaLow / 2) αMuHigh⁻¹ - α_j
  set b₀ : ℝ := α_j * Real.sqrt (∑' v : V, G.μ v)
  refine ⟨fun r ↦ c₀ * r - b₀,
    (tendsto_id.const_mul_atTop' (sub_pos.mpr hsmall)).atTop_add tendsto_const_nhds, ?_⟩
  rintro u _ ⟨ξ, hξ, rfl⟩
  have hL := coercive_graphLaplacianBilinear hG u
  have hξ_norm := dual_norm_le_sharp_of_mem_clarkeSubdiff_comp hμ hj u hξ
  have hξ_abs : |ξ u| ≤ α_j * (Real.sqrt (∑' v : V, G.μ v) + ‖u‖) * ‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact (ξ.le_opNorm u).trans (mul_le_mul_of_nonneg_right hξ_norm (norm_nonneg u))
  have hξ_lo : -(α_j * (Real.sqrt (∑' v : V, G.μ v) + ‖u‖) * ‖u‖) ≤ ξ u := (abs_le.mp hξ_abs).1
  rw [add_apply, graphLaplacianDualOp_apply]
  calc (c₀ * ‖u‖ - b₀) * ‖u‖
      = min (αGammaLow / 2) αMuHigh⁻¹ * ‖u‖ ^ 2 -
          α_j * (Real.sqrt (∑' v : V, G.μ v) + ‖u‖) * ‖u‖ := by
        rw [show c₀ = min (αGammaLow / 2) αMuHigh⁻¹ - α_j from rfl,
          show b₀ = α_j * Real.sqrt (∑' v : V, G.μ v) from rfl]; ring
    _ ≤ graphLaplacianBilinear γ κ u u + ξ u := add_le_add hL hξ_lo

/-- Claim 1 of Theorem 4.2 (lines 521–531): coercivity of `L_{γ,κ}^G + ∂J` when
`alphaJ G α_j < min (αGammaLow / 2) αMuHigh⁻¹`. -/
theorem isCoerciveOp_graphLaplacianAddClarkeSubdiff (hμ : G.HasFiniteVertexMeasure)
    {j : ℝ → ℝ} {α_j : ℝ} (hj : HasSublinearClarkeGrowth j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : alphaJ G α_j < min (αGammaLow / 2) αMuHigh⁻¹) :
    IsCoerciveOp (graphLaplacianAddClarkeSubdiff hG j) :=
  isCoerciveOp_graphLaplacianAddClarkeSubdiff_of_alpha_j hμ hj hG
    (lt_of_le_of_lt (le_alphaJ_of_nonneg G hj.1.le) hsmall)

/-- Claim 2 of Theorem 4.2 (lines 534–572): pseudomonotonicity of `L_{γ,κ}^G + ∂J` on `GraphW0 G`
under `IsCompactSobolevTail G 2`. -/
theorem isPseudomonotoneOp_graphLaplacianAddClarkeSubdiff (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh) :
    IsPseudomonotoneOp (graphLaplacianAddClarkeSubdiff hG j) := by
  let F : GraphW0 G → ℝ := fun w ↦ sumFunctional G j (w0ToVertexL2 G w)
  have hF_lip : LocallyLipschitz F :=
    locallyLipschitz_comp_continuousLinearMap (locallyLipschitz_sumFunctional hμ hj)
      (w0ToVertexL2 G)
  have hrefl := w0_surjective_inclusionInDoubleDual G
  refine ⟨fun u ↦ ?_, ?_, ?_⟩
  · have hne := TauCeti.nonempty_clarkeSubdiff isOpen_univ hF_lip.locallyLipschitzOn (mem_univ u)
    have hcl : IsClosed (graphLaplacianAddClarkeSubdiff hG j u) := by
      have himg : graphLaplacianAddClarkeSubdiff hG j u =
          (Homeomorph.addLeft (graphLaplacianDualOp hG u)) '' TauCeti.clarkeSubdiff F u := by
        ext η
        change (∃ ξ ∈ TauCeti.clarkeSubdiff F u, graphLaplacianDualOp hG u + ξ = η) ↔
          ∃ ξ ∈ TauCeti.clarkeSubdiff F u, graphLaplacianDualOp hG u + ξ = η
        exact Iff.rfl
      rw [himg]
      exact (Homeomorph.addLeft _).isClosed_image.mpr (TauCeti.isClosed_clarkeSubdiff F u)
    have hconv : Convex ℝ (graphLaplacianAddClarkeSubdiff hG j u) := by
      have himg : graphLaplacianAddClarkeSubdiff hG j u =
          (fun ξ ↦ graphLaplacianDualOp hG u + ξ) '' TauCeti.clarkeSubdiff F u := rfl
      rw [himg]; simpa only [add_comm] using (TauCeti.convex_clarkeSubdiff F u).translate _
    exact ⟨hne.image _, hcl, hconv⟩
  · have heq_op : graphLaplacianAddClarkeSubdiff hG j =
        fun u ↦ {graphLaplacianDualOp hG u + ξ | ξ ∈ TauCeti.clarkeSubdiff F (u + 0)} := by
      ext u η
      simp only [graphLaplacianAddClarkeSubdiff_def, add_zero, F, Set.mem_ofPred_eq]
    rw [heq_op]
    exact isFiniteDimWeakUSCOp_add_clarkeSubdiff_translate hrefl hF_lip (graphLaplacianDualOp hG) 0
  · intro u η u₀ hu_weak hη_mem hlimsup v
    choose ξ hξ hη_eq using hη_mem
    obtain ⟨R₀, hR₀⟩ := hu_weak.isBounded_range_of_toWeakSpace.exists_norm_le
    set R : ℝ := max R₀ 0; have hR_nn : 0 ≤ R := le_max_right R₀ 0
    have hu_norm (n : ℕ) : ‖u n‖ ≤ R := (hR₀ (u n) ⟨n, rfl⟩).trans (le_max_left R₀ 0)
    set M : ℝ := α_j * (Real.sqrt (∑' v : V, G.μ v) + R)
    have hM_nn : 0 ≤ M := mul_nonneg hj.1.le (by positivity)
    have hξ_norm (n : ℕ) : ‖ξ n‖ ≤ M :=
      (dual_norm_le_sharp_of_mem_clarkeSubdiff_comp hμ hj (u n) (hξ n)).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (hu_norm n) _) hj.1.le)
    have hw_strong : Tendsto (fun n ↦ w0ToVertexL2 G (u n)) atTop (𝓝 (w0ToVertexL2 G u₀)) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      by_contra hnot; rw [Filter.not_eventually] at hnot
      obtain ⟨ψ, hψ_mono, hψ_far⟩ := Filter.extraction_of_frequently_atTop hnot
      obtain ⟨y, σ, hσ_mono, hy_lim⟩ :=
        (isCompactOperator_w0ToVertexL2 htail).exists_subseq_tendsto
          (u := fun k ↦ u (ψ k)) fun k ↦ hu_norm (ψ k)
      have hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ (VertexL2 G) (w0ToVertexL2 G (u (ψ (σ k)))))
          atTop (𝓝 (toWeakSpace ℝ (VertexL2 G) (w0ToVertexL2 G u₀))) :=
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun g ↦
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak
            (g.comp (w0ToVertexL2 G))).comp (hψ_mono.comp hσ_mono).tendsto_atTop
      have hy_eq : y = w0ToVertexL2 G u₀ := (toWeakSpace ℝ (VertexL2 G)).injective
        (tendsto_nhds_unique (((toWeakSpaceCLM ℝ (VertexL2 G)).continuous.tendsto y).comp hy_lim)
          hy_weak)
      subst hy_eq; obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hy_lim ε hε).exists
      exact hψ_far (σ k) hk
    have hξ_diff0 : Tendsto (fun n ↦ ξ n (u n - u₀)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ M * ‖w0ToVertexL2 G (u n) - w0ToVertexL2 G u₀‖)
        (fun n ↦ ?_) (by simpa using (tendsto_norm.comp
          (hw_strong.sub_const (w0ToVertexL2 G u₀))).const_mul M)
      obtain ⟨ζ, hζ, hξζ⟩ := clarkeSubdiff_comp_continuousLinearMap_subset
        (locallyLipschitz_sumFunctional hμ hj) (w0ToVertexL2_injective G) (u n) (ξ n) (hξ n)
      have hζ_le : ‖ζ‖ ≤ M := (norm_le_sharp_of_mem_clarkeSubdiff hμ hj _ hζ).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add_right ((norm_w0ToVertexL2_le G (u n)).trans (hu_norm n)) _) hj.1.le)
      rw [hξζ, ContinuousLinearMap.comp_apply, (w0ToVertexL2 G).map_sub]
      exact (ζ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hζ_le (norm_nonneg _))
    have hLu₀_diff0 : Tendsto (fun n ↦ graphLaplacianDualOp hG u₀ (u n - u₀)) atTop (𝓝 0) := by
      simpa only [(graphLaplacianDualOp hG u₀).map_sub, sub_self] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak
          (graphLaplacianDualOp hG u₀)).sub_const (graphLaplacianDualOp hG u₀ u₀)
    have hη_bd (n : ℕ) : ‖η n‖ ≤ ‖graphLaplacianDualOp hG‖ * R + M := by
      rw [← hη_eq n]
      exact (norm_add_le _ _).trans (add_le_add
        (((graphLaplacianDualOp hG).le_opNorm (u n)).trans
          (mul_le_mul_of_nonneg_left (hu_norm n) (norm_nonneg _))) (hξ_norm n))
    set B₀ : ℝ := (‖graphLaplacianDualOp hG‖ * R + M) * (R + ‖u₀‖)
    have hη_abs (n : ℕ) : |η n (u n - u₀)| ≤ B₀ := by
      rw [← Real.norm_eq_abs]
      exact ((η n).le_opNorm _).trans (mul_le_mul (hη_bd n)
        ((norm_sub_le _ _).trans (add_le_add (hu_norm n) le_rfl))
        (norm_nonneg _) (by positivity))
    have hbd_ge_eta : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ η n (u n - u₀)) :=
      Filter.isBoundedUnder_of_eventually_ge (a := -B₀)
        (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hη_abs n)).1)
    have hbd_eta : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ η n (u n - u₀)) :=
      Filter.isBoundedUnder_of_eventually_le (a := B₀)
        (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hη_abs n)).2)
    have hL_limsup : Filter.limsup
        (fun n ↦ (graphLaplacianDualOp hG (u n) - graphLaplacianDualOp hG u₀) (u n - u₀))
        atTop ≤ 0 := by
      have h_id : (fun n ↦ (graphLaplacianDualOp hG (u n) - graphLaplacianDualOp hG u₀)
          (u n - u₀)) = fun n ↦ η n (u n - u₀) +
            (-(ξ n (u n - u₀) + graphLaplacianDualOp hG u₀ (u n - u₀))) := by
        ext n; rw [← hη_eq n, sub_apply, add_apply]; ring
      have htail0 := (hξ_diff0.add hLu₀_diff0).neg
      have hadd_lim := limsup_add_le (f := atTop) (u := fun n ↦ η n (u n - u₀))
        (v := fun n ↦ -(ξ n (u n - u₀) + graphLaplacianDualOp hG u₀ (u n - u₀)))
        hbd_ge_eta hbd_eta htail0.isBoundedUnder_ge.isCoboundedUnder_le htail0.isBoundedUnder_le
      have hlim_neg0 := htail0.limsup_eq
      rw [add_zero, neg_zero] at hlim_neg0
      have hlimsup_real : Filter.limsup (fun n ↦ η n (u n - u₀)) atTop ≤ 0 :=
        EReal.coe_le_coe_iff.mp (((EReal.coe_strictMono.monotone.map_limsup_of_continuousAt
          (fun n ↦ η n (u n - u₀)) continuous_coe_real_ereal.continuousAt
          hbd_eta hbd_ge_eta.isCoboundedUnder_le).trans_le hlimsup).trans_eq EReal.coe_zero.symm)
      rw [h_id]; exact hadd_lim.trans (by rw [hlim_neg0]; linarith)
    set c_L : ℝ := min (αGammaLow / 2) αMuHigh⁻¹
    have hcL_pos : 0 < c_L := lt_min (by linarith [hG.1]) (inv_pos.mpr hG.2.2.2.2.1)
    have hnorm_sub0 : Tendsto (fun n ↦ ‖u n - u₀‖) atTop (𝓝 0) := by
      have hsq_tend0 : Tendsto (fun n ↦ ‖u n - u₀‖ ^ 2) atTop (𝓝 0) := by
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        have hbd_le_L : atTop.IsBoundedUnder (· ≤ ·)
            (fun n ↦ (graphLaplacianDualOp hG (u n) - graphLaplacianDualOp hG u₀) (u n - u₀)) := by
          obtain ⟨B₁, hB₁⟩ := hbd_eta
          obtain ⟨B₂, hB₂⟩ := ((hξ_diff0.add hLu₀_diff0).neg).isBoundedUnder_le
          rw [Filter.eventually_map] at hB₁ hB₂
          refine ⟨B₁ + B₂, ?_⟩
          rw [Filter.eventually_map]
          filter_upwards [hB₁, hB₂] with n hn₁ hn₂
          rw [← hη_eq n, add_apply] at hn₁
          rw [sub_apply]
          linarith
        have hev_lt := Filter.eventually_lt_of_limsup_lt
          (hL_limsup.trans_lt (mul_pos hcL_pos hε)) hbd_le_L
        obtain ⟨N, hN⟩ := hev_lt.exists_forall_of_atTop
        refine ⟨N, fun n hn ↦ ?_⟩
        have hsm := strongMonotone_graphLaplacianDualOp hG (u n) u₀
        have hlt : c_L * ‖u n - u₀‖ ^ 2 < c_L * ε := hsm.trans_lt (hN n hn)
        have hnorm_lt : ‖u n - u₀‖ ^ 2 < ε := (mul_lt_mul_iff_right₀ hcL_pos).mp hlt
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
        exact hnorm_lt
      have hsqrt_tend0 : Tendsto (fun n ↦ Real.sqrt (‖u n - u₀‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend0
      rw [Real.sqrt_zero] at hsqrt_tend0
      exact hsqrt_tend0.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    have hu_strong : Tendsto u atTop (𝓝 u₀) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_sub0
    let a : ℕ → ℝ := fun n ↦ η n (u n - v)
    have ha_bd_le_ge :
        atTop.IsBoundedUnder (· ≤ ·) a ∧ atTop.IsBoundedUnder (· ≥ ·) a := by
      have habs (n : ℕ) : |a n| ≤ (‖graphLaplacianDualOp hG‖ * R + M) * (R + ‖v‖) := by
        rw [← Real.norm_eq_abs]
        exact ((η n).le_opNorm _).trans (mul_le_mul (hη_bd n)
          ((norm_sub_le _ _).trans (add_le_add (hu_norm n) le_rfl))
          (norm_nonneg _) (by positivity))
      exact ⟨isBoundedUnder_of_eventually_le (Eventually.of_forall fun n ↦ (abs_le.mp (habs n)).2),
        isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n ↦ (abs_le.mp (habs n)).1)⟩
    have ha_freq (k : ℕ) : ∃ᶠ n in atTop, a n < Filter.liminf a atTop + 1 / ((k : ℝ) + 1) :=
      Filter.frequently_lt_of_liminf_lt ha_bd_le_ge.1.isCoboundedUnder_ge
        (lt_add_of_pos_right (Filter.liminf a atTop) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    let ψ : ℕ → ℕ := Nat.rec
      ((Filter.frequently_atTop.mp (ha_freq 0) 0).choose)
      (fun k prev ↦ (Filter.frequently_atTop.mp (ha_freq (k + 1)) (prev + 1)).choose)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (Filter.frequently_atTop.mp (ha_freq (k + 1)) (ψ k + 1)).choose_spec.1
    have hψ_lt (k : ℕ) : a (ψ k) < Filter.liminf a atTop + 1 / ((k : ℝ) + 1) := by
      cases k with
      | zero => exact (Filter.frequently_atTop.mp (ha_freq 0) 0).choose_spec.2
      | succ k => exact (Filter.frequently_atTop.mp (ha_freq (k + 1)) (ψ k + 1)).choose_spec.2
    have hrefl_dual := TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl
    obtain ⟨-, ⟨ξ₀, -, rfl⟩, φ₂, hφ₂_mono, hξ_weak⟩ :=
      (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
        (TauCeti.isCompact_toWeakSpace_closedBall hrefl_dual 0 M))
      (x := fun k ↦ toWeakSpace ℝ (StrongDual ℝ (GraphW0 G)) (ξ (ψ k))) fun k ↦
        Set.mem_image_of_mem _
          (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hξ_norm (ψ k)))
    let φ : ℕ → ℕ := ψ ∘ φ₂
    have hφ_mono : StrictMono φ := hψ_mono.comp hφ₂_mono
    refine ⟨graphLaplacianDualOp hG u₀ + ξ₀,
      ⟨ξ₀, mem_clarkeSubdiff_of_tendsto_weakDual hF_lip (hu_strong.comp hφ_mono.tendsto_atTop)
        (fun k ↦ hξ (φ k))
        (((weakSpaceStrongDualEquivWeakDual hrefl).continuous.tendsto _).comp hξ_weak), rfl⟩,
      (EReal.coe_le_coe_iff.mpr ?_).trans_eq
        (EReal.coe_strictMono.monotone.map_liminf_of_continuousAt a
          continuous_coe_real_ereal.continuousAt
          ha_bd_le_ge.1.isCoboundedUnder_ge ha_bd_le_ge.2)⟩
    have hlim_sub : Tendsto (fun k ↦ a (φ k)) atTop
        (𝓝 ((graphLaplacianDualOp hG u₀ + ξ₀) (u₀ - v))) := by
      have hL_eval : Tendsto (fun k ↦ graphLaplacianDualOp hG (u (φ k)) (u (φ k) - v)) atTop
          (𝓝 (graphLaplacianDualOp hG u₀ (u₀ - v))) := by
        set C_L : ℝ := max (αGammaHigh / 2) αMuLow⁻¹
        have hC_nn : 0 ≤ C_L := le_trans (div_nonneg hG.2.1.le (by norm_num)) (le_max_left _ _)
        have h1 : Tendsto (fun k ↦
            graphLaplacianDualOp hG (u (φ k)) (u (φ k) - v) -
              graphLaplacianDualOp hG u₀ (u (φ k) - v)) atTop (𝓝 0) := by
          refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
          set K : ℝ := C_L * (R + ‖u₀‖ + ‖u₀ - v‖) + 1
          have hK_pos : 0 < K := by positivity
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_sub0 (ε / K) (div_pos hε hK_pos)
          refine ⟨N, fun k hk ↦ ?_⟩
          have hnk := hN (φ k) (hk.trans (hφ_mono.id_le k))
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnk
          rw [Real.dist_eq, sub_zero, graphLaplacianDualOp_apply, graphLaplacianDualOp_apply,
            show graphLaplacianBilinear γ κ (u (φ k)) (u (φ k) - v) -
              graphLaplacianBilinear γ κ u₀ (u (φ k) - v) =
              graphLaplacianBilinear γ κ (u (φ k) - u₀) (u (φ k) - v) by
            rw [show u (φ k) = (u (φ k) - u₀) + u₀ by abel,
              graphLaplacianBilinear_add_left hG, add_sub_cancel_right]; congr 1; abel]
          have hsub_le : ‖u (φ k) - v‖ ≤ R + ‖u₀‖ + ‖u₀ - v‖ := by
            rw [(sub_add_sub_cancel (u (φ k)) u₀ v).symm]
            linarith [norm_add_le (u (φ k) - u₀) (u₀ - v),
              norm_sub_le (u (φ k)) u₀, hu_norm (φ k)]
          calc |graphLaplacianBilinear γ κ (u (φ k) - u₀) (u (φ k) - v)|
              ≤ C_L * ‖u (φ k) - u₀‖ * ‖u (φ k) - v‖ := abs_graphLaplacianBilinear_le hG _ _
            _ ≤ C_L * ‖u (φ k) - u₀‖ * (R + ‖u₀‖ + ‖u₀ - v‖) := by gcongr
            _ = C_L * (R + ‖u₀‖ + ‖u₀ - v‖) * ‖u (φ k) - u₀‖ := by ring
            _ ≤ K * ‖u (φ k) - u₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ < K * (ε / K) := mul_lt_mul_of_pos_left hnk hK_pos
            _ = ε := mul_div_cancel₀ _ hK_pos.ne'
        have h2 : Tendsto (fun k ↦ graphLaplacianDualOp hG u₀ (u (φ k) - v)) atTop
            (𝓝 (graphLaplacianDualOp hG u₀ (u₀ - v))) :=
          (graphLaplacianDualOp hG u₀).continuous.tendsto _ |>.comp
            ((hu_strong.comp hφ_mono.tendsto_atTop).sub_const v)
        have h12 := h1.add h2; rw [zero_add] at h12
        exact h12.congr fun k ↦ sub_add_cancel _ _
      have hξ_u₀v : Tendsto (fun k ↦ ξ (φ k) (u₀ - v)) atTop (𝓝 (ξ₀ (u₀ - v))) :=
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hξ_weak
          (NormedSpace.inclusionInDoubleDual ℝ (GraphW0 G) (u₀ - v))
      have htot := (hL_eval.add (hξ_diff0.comp hφ_mono.tendsto_atTop)).add hξ_u₀v
      rw [add_zero] at htot; refine htot.congr fun k ↦ ?_
      dsimp [a, φ]; rw [← hη_eq (ψ (φ₂ k)), add_apply,
        (sub_add_sub_cancel (u (ψ (φ₂ k))) u₀ v).symm, (ξ (ψ (φ₂ k))).map_add]; ring
    have hrhs_lim : Tendsto (fun k : ℕ ↦ Filter.liminf a atTop + 1 / ((k : ℝ) + 1))
        atTop (𝓝 (Filter.liminf a atTop)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := Filter.liminf a atTop)).add
          tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_of_tendsto_of_tendsto hlim_sub hrhs_lim (Filter.Eventually.of_forall fun k ↦ ?_)
    have hdiv : (1 : ℝ) / ((φ₂ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (hφ₂_mono.id_le k) 1)
    exact (hψ_lt (φ₂ k)).le.trans (add_le_add_right hdiv _)

/-- Sharp existence of a solution to `\eqref{prob0}` under lowercase
`α_j < min (αGammaLow / 2) αMuHigh⁻¹`. -/
theorem exists_ellipticInclusionSol_of_alpha_j (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : α_j < min (αGammaLow / 2) αMuHigh⁻¹)
    (f : StrongDual ℝ (GraphW0 G)) :
    ∃ φ : GraphW0 G, IsEllipticInclusionSol hG j f φ :=
  exists_mem_of_isPseudomonotoneOp (w0_surjective_inclusionInDoubleDual G)
    (isBoundedMultivaluedOp_graphLaplacianAddClarkeSubdiff hμ hj hG)
    (isCoerciveOp_graphLaplacianAddClarkeSubdiff_of_alpha_j hμ hj hG hsmall)
    (isPseudomonotoneOp_graphLaplacianAddClarkeSubdiff hμ htail hj hG) f

/-- Sharp weak-solution existence under lowercase `α_j < min (αGammaLow / 2) αMuHigh⁻¹`. -/
theorem exists_ellipticWeakSol_of_alpha_j (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : α_j < min (αGammaLow / 2) αMuHigh⁻¹)
    (f : StrongDual ℝ (GraphW0 G)) :
    ∃ φ : GraphW0 G, IsEllipticWeakSol γ κ j f φ :=
  let ⟨φ, hsol⟩ := exists_ellipticInclusionSol_of_alpha_j hμ htail hj hG hsmall f
  ⟨φ, isEllipticWeakSol_of_isEllipticInclusionSol hμ hj hG hsol⟩

/-- Existence of a solution to `\eqref{prob0}` under `HasGraphWeightBounds` when
`alphaJ G α_j < min (αGammaLow / 2) αMuHigh⁻¹` (``, Theorem 4.2). -/
theorem exists_ellipticInclusionSol (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : alphaJ G α_j < min (αGammaLow / 2) αMuHigh⁻¹) (f : StrongDual ℝ (GraphW0 G)) :
    ∃ φ : GraphW0 G, IsEllipticInclusionSol hG j f φ :=
  exists_ellipticInclusionSol_of_alpha_j hμ htail hj hG
    (lt_of_le_of_lt (le_alphaJ_of_nonneg G hj.1.le) hsmall) f

/-- Theorem 4.2 (``, lines 495–500): existence of a weak solution `\eqref{prob3}`
under `HasGraphWeightBounds` when `alphaJ G α_j < min (αGammaLow / 2) αMuHigh⁻¹`. -/
theorem exists_ellipticWeakSol (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : alphaJ G α_j < min (αGammaLow / 2) αMuHigh⁻¹) (f : StrongDual ℝ (GraphW0 G)) :
    ∃ φ : GraphW0 G, IsEllipticWeakSol γ κ j f φ :=
  exists_ellipticWeakSol_of_alpha_j hμ htail hj hG
    (lt_of_le_of_lt (le_alphaJ_of_nonneg G hj.1.le) hsmall) f

/-- Existence of a solution to `\eqref{prob0}` under `HasGraphWeightBoundsInv` when
`alphaJ G α_j < min (αGammaLow / 2) αMuLow` (Theorem 4.2). -/
theorem exists_ellipticInclusionSol_of_inv (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : alphaJ G α_j < min (αGammaLow / 2) αMuLow) (f : StrongDual ℝ (GraphW0 G)) :
    ∃ φ : GraphW0 G, IsEllipticInclusionSol hG.toBounds j f φ :=
  exists_ellipticInclusionSol hμ htail hj hG.toBounds (by simpa only [inv_inv] using hsmall) f

/-- Theorem 4.2 (``, lines 495–500) under `HasGraphWeightBoundsInv` when
`alphaJ G α_j < min (αGammaLow / 2) αMuLow`. -/
theorem exists_ellipticWeakSol_of_inv (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {j : ℝ → ℝ} {α_j : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : alphaJ G α_j < min (αGammaLow / 2) αMuLow) (f : StrongDual ℝ (GraphW0 G)) :
    ∃ φ : GraphW0 G, IsEllipticWeakSol γ κ j f φ :=
  exists_ellipticWeakSol hμ htail hj hG.toBounds (by simpa only [inv_inv] using hsmall) f

end ExistenceTheorem

/-! ### Uniqueness Theorem (Hypothesis `H(j^0)` and Theorem 4.3) -/

section UniquenessTheorem

variable {V : Type u}

/-- Hypothesis `H(j^0)` (lines 576–580): `0 < α_j0` and
`j°(s; t - s) + j°(t; s - t) ≤ α_j0 * |t - s|^2`. -/
def HasMonotoneClarkeGrowth (j : ℝ → ℝ) (α_j0 : ℝ) : Prop :=
  0 < α_j0 ∧ ∀ s t : ℝ,
    TauCeti.clarkeDirDeriv j s (t - s) + TauCeti.clarkeDirDeriv j t (s - t) ≤
      α_j0 * |t - s| ^ 2

/-- Definitional unfolding of `HasMonotoneClarkeGrowth`. -/
theorem hasMonotoneClarkeGrowth_def (j : ℝ → ℝ) (α_j0 : ℝ) :
    HasMonotoneClarkeGrowth j α_j0 ↔
      0 < α_j0 ∧ ∀ s t : ℝ,
        TauCeti.clarkeDirDeriv j s (t - s) + TauCeti.clarkeDirDeriv j t (s - t) ≤
          α_j0 * |t - s| ^ 2 := by rfl

variable {G : WeightedDigraph V} [Fact G.IsLocallyFinite]

/-- Theorem 4.3 (uniqueness, lines 581–603): any two weak solutions coincide under
`max α_j0 α_j < min (αGammaLow / 2) αMuHigh⁻¹`. -/
theorem unique_ellipticWeakSol (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j α_j0 : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (hj0 : HasMonotoneClarkeGrowth j α_j0)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : max α_j0 α_j < min (αGammaLow / 2) αMuHigh⁻¹)
    {f : StrongDual ℝ (GraphW0 G)} {φ₁ φ₂ : GraphW0 G}
    (hφ₁ : IsEllipticWeakSol γ κ j f φ₁) (hφ₂ : IsEllipticWeakSol γ κ j f φ₂) :
    φ₁ = φ₂ := by
  have h1 := hφ₁ φ₂; have h2 := hφ₂ φ₁
  have hf_sum : f (φ₂ - φ₁) + f (φ₁ - φ₂) = 0 := by
    rw [← f.map_add, sub_add_sub_cancel', sub_self, f.map_zero]
  have hL_sum : graphLaplacianBilinear γ κ φ₁ (φ₂ - φ₁) +
      graphLaplacianBilinear γ κ φ₂ (φ₁ - φ₂) =
      -graphLaplacianBilinear γ κ (φ₂ - φ₁) (φ₂ - φ₁) := by
    have hneg : φ₁ - φ₂ = -(φ₂ - φ₁) := (neg_sub φ₂ φ₁).symm
    have hr1 : graphLaplacianBilinear γ κ φ₂ (φ₁ - φ₂) =
        -graphLaplacianBilinear γ κ φ₂ (φ₂ - φ₁) := by
      rw [hneg, ← neg_one_smul ℝ (φ₂ - φ₁), graphLaplacianBilinear_smul_right]; ring
    have hl1 : graphLaplacianBilinear γ κ (φ₁ + (-1 : ℝ) • φ₂) (φ₂ - φ₁) =
        graphLaplacianBilinear γ κ φ₁ (φ₂ - φ₁) +
          (-1 : ℝ) * graphLaplacianBilinear γ κ φ₂ (φ₂ - φ₁) := by
      rw [graphLaplacianBilinear_add_left hG, graphLaplacianBilinear_smul_left]
    have hsub : φ₁ + (-1 : ℝ) • φ₂ = -(φ₂ - φ₁) := by
      rw [neg_one_smul, ← sub_eq_add_neg]; exact (neg_sub φ₂ φ₁).symm
    rw [hsub, ← neg_one_smul ℝ (φ₂ - φ₁), graphLaplacianBilinear_smul_left] at hl1; linarith
  have hs_pair (a b : GraphW0 G) : Summable (fun v : V ↦
      G.μ v * TauCeti.clarkeDirDeriv j (a.1 v) (b.1 v - a.1 v)) := by
    refine (summable_clarkeDirDeriv_sumFunctional hμ hj (w0ToVertexL2 G a)
      (w0ToVertexL2 G (b - a))).congr fun v ↦ ?_
    rw [graphW1p0ToVertexLp_apply, (w0ToVertexL2 G).map_sub, WeightedLp.sub_apply,
      graphW1p0ToVertexLp_apply, graphW1p0ToVertexLp_apply]
  have hs1 := hs_pair φ₁ φ₂; have hs2 := hs_pair φ₂ φ₁
  have hj_sum : (∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ₁.1 v) (φ₂.1 v - φ₁.1 v)) +
      (∑' v : V, G.μ v * TauCeti.clarkeDirDeriv j (φ₂.1 v) (φ₁.1 v - φ₂.1 v)) ≤
      α_j0 * ‖φ₂ - φ₁‖ ^ 2 := by
    rw [(hs1.tsum_add hs2).symm]
    have hle := Summable.tsum_le_tsum (fun v ↦ ?_) (hs1.add hs2)
      ((weightedL2_summable_sq (w0ToVertexL2 G (φ₂ - φ₁))).mul_left α_j0)
    · rw [tsum_mul_left, ← weightedL2_norm_sq_eq] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_w0ToVertexL2_le G (φ₂ - φ₁)) 2) hj0.1.le)
    · have hv := mul_le_mul_of_nonneg_left (hj0.2 (φ₁.1 v) (φ₂.1 v)) (G.μ_pos v).le
      have hsq : |φ₂.1 v - φ₁.1 v| ^ 2 = (w0ToVertexL2 G (φ₂ - φ₁) v) ^ 2 := by
        rw [sq_abs, (w0ToVertexL2 G).map_sub, WeightedLp.sub_apply, graphW1p0ToVertexLp_apply,
          graphW1p0ToVertexLp_apply]
      rw [hsq] at hv; linarith
  have hcoerc := coercive_graphLaplacianBilinear hG (φ₂ - φ₁)
  have hα_lt : α_j0 < min (αGammaLow / 2) αMuHigh⁻¹ := lt_of_le_of_lt (le_max_left _ _) hsmall
  have hnonpos : (α_j0 - min (αGammaLow / 2) αMuHigh⁻¹) * ‖φ₂ - φ₁‖ ^ 2 ≥ 0 := by linarith
  have hnorm0 : ‖φ₂ - φ₁‖ = 0 := by
    by_contra hne; have hpos : 0 < ‖φ₂ - φ₁‖ ^ 2 := sq_pos_of_ne_zero hne; nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

/-- Theorem 4.3 (existence and uniqueness, lines 581–603) under `HasGraphWeightBounds` when
`max α_j0 α_j < min (αGammaLow / 2) αMuHigh⁻¹`. -/
theorem existsUnique_ellipticWeakSol (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {j : ℝ → ℝ} {α_j α_j0 : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (hj0 : HasMonotoneClarkeGrowth j α_j0)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBounds G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : max α_j0 α_j < min (αGammaLow / 2) αMuHigh⁻¹) (f : StrongDual ℝ (GraphW0 G)) :
    ∃! φ : GraphW0 G, IsEllipticWeakSol γ κ j f φ :=
  let ⟨φ, hφ⟩ := exists_ellipticWeakSol_of_alpha_j hμ htail hj hG
    (lt_of_le_of_lt (le_max_right _ _) hsmall) f
  ⟨φ, hφ, fun _ hψ ↦ unique_ellipticWeakSol hμ hj hj0 hG hsmall hψ hφ⟩

/-- Uniqueness of weak solutions under `HasGraphWeightBoundsInv` (Theorem 4.3). -/
theorem unique_ellipticWeakSol_of_inv (hμ : G.HasFiniteVertexMeasure) {j : ℝ → ℝ} {α_j α_j0 : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (hj0 : HasMonotoneClarkeGrowth j α_j0)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : max α_j0 α_j < min (αGammaLow / 2) αMuLow)
    {f : StrongDual ℝ (GraphW0 G)} {φ₁ φ₂ : GraphW0 G}
    (hφ₁ : IsEllipticWeakSol γ κ j f φ₁) (hφ₂ : IsEllipticWeakSol γ κ j f φ₂) :
    φ₁ = φ₂ :=
  unique_ellipticWeakSol hμ hj hj0 hG.toBounds (by simpa only [inv_inv] using hsmall) hφ₁ hφ₂

/-- Existence and uniqueness of weak solutions under `HasGraphWeightBoundsInv` (Theorem 4.3). -/
theorem existsUnique_ellipticWeakSol_of_inv (hμ : G.HasFiniteVertexMeasure)
    (htail : IsCompactSobolevTail G 2) {j : ℝ → ℝ} {α_j α_j0 : ℝ}
    (hj : HasSublinearClarkeGrowth j α_j) (hj0 : HasMonotoneClarkeGrowth j α_j0)
    {γ : G.edgeSet → ℝ} {κ : V → ℝ} {αGammaLow αGammaHigh αMuLow αMuHigh : ℝ}
    (hG : HasGraphWeightBoundsInv G γ κ αGammaLow αGammaHigh αMuLow αMuHigh)
    (hsmall : max α_j0 α_j < min (αGammaLow / 2) αMuLow) (f : StrongDual ℝ (GraphW0 G)) :
    ∃! φ : GraphW0 G, IsEllipticWeakSol γ κ j f φ :=
  existsUnique_ellipticWeakSol hμ htail hj hj0 hG.toBounds
    (by simpa only [inv_inv] using hsmall) f

end UniquenessTheorem

/-! ### Counterexample for `(G_2)` Ratio Bounds -/

section WeightBoundsCounterexample

/-- Single-vertex loopless graph used in `counterexample_weightBounds_coercivity`. -/
def weightBoundsCounterexampleGraph : WeightedDigraph Unit where
  edgeSet := ∅; ρ e := False.elim e.2; μ _ := 1
  ρ_pos e := False.elim e.2; μ_pos _ := zero_lt_one; ρ_symm he _ := False.elim he

instance instFactWeightBoundsCounterexampleLocallyFinite :
    Fact weightBoundsCounterexampleGraph.IsLocallyFinite :=
  have : IsEmpty weightBoundsCounterexampleGraph.edgeSet := ⟨fun e ↦ e.2⟩
  ⟨⟨fun _ ↦ Summable.of_finite, fun _ ↦ Summable.of_finite⟩⟩

/-- Empty edge weight function for `weightBoundsCounterexampleGraph`. -/
def weightBoundsCounterexampleGamma : weightBoundsCounterexampleGraph.edgeSet → ℝ :=
  fun e ↦ False.elim e.2

/-- Constant vertex potential `κ () = 1 / 100` for `weightBoundsCounterexampleGraph`. -/
def weightBoundsCounterexampleKappa : Unit → ℝ := fun _ ↦ 1 / 100

/-- Quadratic nonconvex potential `j(s) = -(1 / 2) * s ^ 2` satisfying sublinear Clarke growth
with constant `α_j = 1` except with negative coercivity on the 1-vertex graph. -/
def weightBoundsCounterexampleJ : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * s ^ 2

private lemma clarkeDirDeriv_weightBoundsCounterexampleJ (s d : ℝ) :
    TauCeti.clarkeDirDeriv weightBoundsCounterexampleJ s d = -s * d := by
  have hlim : Tendsto (fun p : ℝ × ℝ ↦
      (weightBoundsCounterexampleJ (p.1 + p.2 • d) - weightBoundsCounterexampleJ p.1) / p.2)
      (𝓝 s ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-s * d)) := by
    have hcont : Tendsto (fun p : ℝ × ℝ ↦ -p.1 * d - (1 / 2 : ℝ) * p.2 * d ^ 2)
        (𝓝 s ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-s * d - (1 / 2 : ℝ) * 0 * d ^ 2)) :=
      (tendsto_fst.neg.mul_const d).sub
        (((tendsto_snd.mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)).const_mul
          (1 / 2 : ℝ)).mul_const (d ^ 2))
    rw [show -s * d - (1 / 2 : ℝ) * 0 * d ^ 2 = -s * d by ring] at hcont
    refine hcont.congr' ?_
    filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p ⟨_, hp⟩
    have hp0 : p.2 ≠ 0 := ne_of_gt hp
    dsimp [weightBoundsCounterexampleJ]; field_simp [hp0]; ring
  rw [TauCeti.clarkeDirDeriv_def, hlim.limsup_eq]

/-- Counterexample to Theorem 4.2 under literal `(G_2)` (`main.tex`, lines 454, 498, 510–516):
on the single-vertex graph with `μ () = 1`, `κ () = 1 / 100`, `αGammaLow = αGammaHigh = 20`,
`αMuLow = 10`, `αMuHigh = 200`, and `j(s) = -(1/2) s^2` (`α_j = 1`), both literal
`HasGraphWeightBounds` and `HasSublinearClarkeGrowth j 1` hold with
`alphaJ G 1 < min (αGammaLow / 2) αMuLow`, yet coercivity of `L_{γ,κ}^G + ∂J` fails. -/
theorem counterexample_weightBounds_coercivity :
    ∃ (hG : HasGraphWeightBounds weightBoundsCounterexampleGraph weightBoundsCounterexampleGamma
        weightBoundsCounterexampleKappa 20 20 10 200),
      HasSublinearClarkeGrowth weightBoundsCounterexampleJ 1 ∧
      alphaJ weightBoundsCounterexampleGraph 1 < min ((20 : ℝ) / 2) 10 ∧
      (∃ φ : GraphW0 weightBoundsCounterexampleGraph, φ ≠ 0 ∧
        ∃ ξ ∈ TauCeti.clarkeSubdiff (fun u : GraphW0 weightBoundsCounterexampleGraph ↦
          sumFunctional weightBoundsCounterexampleGraph weightBoundsCounterexampleJ
            (w0ToVertexL2 weightBoundsCounterexampleGraph u)) φ,
          (graphLaplacianDualOp hG φ + ξ) φ < 0) ∧
      ¬ IsCoerciveOp (graphLaplacianAddClarkeSubdiff hG weightBoundsCounterexampleJ) := by
  let G₀ := weightBoundsCounterexampleGraph; let γ₀ := weightBoundsCounterexampleGamma
  let κ₀ := weightBoundsCounterexampleKappa; let j₀ := weightBoundsCounterexampleJ
  have hemp : IsEmpty G₀.edgeSet := ⟨fun e ↦ e.2⟩
  have hG : HasGraphWeightBounds G₀ γ₀ κ₀ 20 20 10 200 :=
    ⟨by norm_num, by norm_num, fun e ↦ False.elim e.2, by norm_num, by norm_num, fun _ ↦ by
      dsimp [G₀, κ₀, weightBoundsCounterexampleGraph, weightBoundsCounterexampleKappa]; norm_num⟩
  have hj : HasSublinearClarkeGrowth j₀ 1 := by
    refine ⟨zero_lt_one, fun x ↦ ?_, fun s ζ hζ ↦ ?_⟩
    · refine ⟨‖x‖₊ + 1, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
        LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
      have ha' : |a| ≤ |x| + 1 := by
        have : |a - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ha
        linarith [abs_sub_abs_le_abs_sub a x]
      have hb' : |b| ≤ |x| + 1 := by
        have : |b - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hb
        linarith [abs_sub_abs_le_abs_sub b x]
      rw [Real.dist_eq, Real.dist_eq,
        show j₀ a - j₀ b = (-(a + b) / 2) * (a - b) by
          dsimp [j₀, weightBoundsCounterexampleJ]; ring, abs_mul]
      have hab : |-(a + b) / 2| ≤ |x| + 1 := by
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]; linarith [abs_add_le a b]
      exact (mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans_eq (by push_cast; rfl)
    · have h1 := hζ 1; have h2 := hζ (-1)
      rw [clarkeDirDeriv_weightBoundsCounterexampleJ] at h1 h2
      have hs1 : ζ (-1) = -(ζ 1) := by rw [← neg_one_smul ℝ (1 : ℝ), ζ.map_smul]; ring
      rw [hs1] at h2; rw [abs_le]
      exact ⟨by linarith [le_abs_self s], by linarith [neg_le_abs s]⟩
  have hsmall : alphaJ G₀ 1 < min ((20 : ℝ) / 2) 10 := by
    have hμ_tot : (∑' v : Unit, G₀.μ v) = 1 := by
      rw [tsum_fintype]; simp [G₀, weightBoundsCounterexampleGraph]
    have hsqrt_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [alphaJ_def, hμ_tot]; norm_num; linarith
  let φ : GraphW0 G₀ := finsuppToW0 G₀ (Finsupp.single () 1)
  have hφ_val : φ.1 () = 1 := by simp [φ]
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : GraphW0 G₀ ↦ u.1 ()) h0
    have hz : (0 : GraphW0 G₀).1 () = 0 := by
      rw [← graphW1p0ToVertexLp_apply, (w0ToVertexL2 G₀).map_zero, WeightedLp.zero_apply]
    linarith
  have hinner_eq (u w : GraphW0 G₀) : inner ℝ u w = u.1 () * w.1 () := by
    rw [w0_inner_eq, weightedL2_inner_eq, weightedL2_inner_eq, tsum_fintype, tsum_empty,
      Fintype.sum_unique]
    change G₀.μ () * w0ToVertexL2 G₀ u () * w0ToVertexL2 G₀ w () + 0 = _
    rw [graphW1p0ToVertexLp_apply, graphW1p0ToVertexLp_apply]
    simp [G₀, weightBoundsCounterexampleGraph]
  have hdir_w (u w : GraphW0 G₀) :
      TauCeti.clarkeDirDeriv (fun z : GraphW0 G₀ ↦
        sumFunctional G₀ j₀ (w0ToVertexL2 G₀ z)) u w = -inner ℝ u w := by
    have hJ_eq (z : GraphW0 G₀) : sumFunctional G₀ j₀ (w0ToVertexL2 G₀ z) = j₀ (z.1 ()) := by
      rw [sumFunctional_def, tsum_fintype, Fintype.sum_unique]
      change G₀.μ () * j₀ (w0ToVertexL2 G₀ z ()) = _
      rw [graphW1p0ToVertexLp_apply]; simp [G₀, weightBoundsCounterexampleGraph]
    have hlim : Tendsto (fun p : GraphW0 G₀ × ℝ ↦
        (j₀ ((p.1 + p.2 • w).1 ()) - j₀ (p.1.1 ())) / p.2)
        (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-inner ℝ u w)) := by
      have heval_cont : Continuous (fun z : GraphW0 G₀ ↦ z.1 ()) :=
        (w0EvalCLM G₀ ()).continuous.congr fun z ↦ w0EvalCLM_apply G₀ () z
      have hcont : Tendsto (fun p : GraphW0 G₀ × ℝ ↦
          -(p.1.1 ()) * w.1 () - (1 / 2 : ℝ) * p.2 * (w.1 ()) ^ 2)
          (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-u.1 () * w.1 () - (1 / 2 : ℝ) * 0 * (w.1 ()) ^ 2)) :=
        ((heval_cont.continuousAt.tendsto.comp tendsto_fst).neg.mul_const (w.1 ())).sub
          (((tendsto_snd.mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)).const_mul
            (1 / 2 : ℝ)).mul_const ((w.1 ()) ^ 2))
      rw [show -u.1 () * w.1 () - (1 / 2 : ℝ) * 0 * (w.1 ()) ^ 2 = -inner ℝ u w by
        rw [hinner_eq]; ring] at hcont
      refine hcont.congr' ?_
      filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with
        p ⟨_, hp2⟩
      have hp0 : p.2 ≠ 0 := ne_of_gt hp2
      have hadd : (p.1 + p.2 • w).1 () = p.1.1 () + p.2 * w.1 () := by
        rw [← graphW1p0ToVertexLp_apply, (w0ToVertexL2 G₀).map_add, (w0ToVertexL2 G₀).map_smul,
          WeightedLp.add_apply, WeightedLp.smul_apply, graphW1p0ToVertexLp_apply,
          graphW1p0ToVertexLp_apply]
      rw [hadd]; dsimp [j₀, weightBoundsCounterexampleJ]; field_simp [hp0]; ring
    rw [show (fun z : GraphW0 G₀ ↦ sumFunctional G₀ j₀ (w0ToVertexL2 G₀ z)) =
        fun z ↦ j₀ (z.1 ()) from funext hJ_eq, TauCeti.clarkeDirDeriv_def, hlim.limsup_eq]
  let ξ_of (u : GraphW0 G₀) : StrongDual ℝ (GraphW0 G₀) := -(InnerProductSpace.toDual ℝ _ u)
  have hξ_mem (u : GraphW0 G₀) :
      ξ_of u ∈ TauCeti.clarkeSubdiff (fun z : GraphW0 G₀ ↦
        sumFunctional G₀ j₀ (w0ToVertexL2 G₀ z)) u := fun w ↦ by
    rw [hdir_w]; change -(InnerProductSpace.toDual ℝ (GraphW0 G₀) u w) ≤ -inner ℝ u w
    rw [InnerProductSpace.toDual_apply_apply]
  have hφ_in : inner ℝ φ φ = 1 := by rw [hinner_eq, hφ_val]; ring
  have hpair_smul (r : ℝ) :
      (graphLaplacianDualOp hG (r • φ) + ξ_of (r • φ)) (r • φ) = -(99 / 100 : ℝ) * r ^ 2 := by
    have hL_val : graphLaplacianBilinear γ₀ κ₀ (r • φ) (r • φ) = (1 / 100 : ℝ) * r ^ 2 := by
      rw [graphLaplacianBilinear_def, tsum_empty, tsum_fintype, Fintype.sum_unique]
      have hrφ : (r • φ).1 () = r * φ.1 () := by
        rw [← graphW1p0ToVertexLp_apply, (w0ToVertexL2 G₀).map_smul,
          WeightedLp.smul_apply, graphW1p0ToVertexLp_apply]
      rw [hrφ, hφ_val]; simp [κ₀, weightBoundsCounterexampleKappa]; ring
    have hξ_val : ξ_of (r • φ) (r • φ) = -r ^ 2 := by
      rw [show ξ_of (r • φ) (r • φ) = -((InnerProductSpace.toDual ℝ _ (r • φ)) (r • φ)) from rfl,
        InnerProductSpace.toDual_apply_apply, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hφ_in]; ring
    rw [add_apply, graphLaplacianDualOp_apply, hL_val, hξ_val]; ring
  refine ⟨hG, hj, hsmall, ⟨φ, hφ_ne, ξ_of φ, hξ_mem φ, by
    have := hpair_smul 1; rw [one_smul] at this; linarith⟩, fun ⟨c, hc_top, hc_le⟩ ↦ ?_⟩
  have hφ_norm : ‖φ‖ = 1 := by
    have : ‖φ‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hφ_in]
    nlinarith [norm_nonneg φ]
  obtain ⟨R, hR⟩ := (tendsto_atTop.mp hc_top 1).exists_forall_of_atTop
  set r : ℝ := max R 1; have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hr_norm : ‖r • φ‖ = r := by simp [norm_smul, abs_of_pos hr_pos, hφ_norm]
  have h1 := hc_le (r • φ) _ ⟨ξ_of (r • φ), hξ_mem (r • φ), rfl⟩
  rw [hr_norm, hpair_smul] at h1; have := hR r (le_max_left R 1); nlinarith
end WeightBoundsCounterexample
end Papers.arxiv_2106_05136

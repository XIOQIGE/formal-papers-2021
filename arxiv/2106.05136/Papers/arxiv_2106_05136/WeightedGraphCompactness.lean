module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
Sultana Ben Aadi, Mourad El Ouali, and Anand Srivastav, "Hemivariational Inequalities on
Graphs", arXiv:2106.05136 (v1), https://arxiv.org/abs/2106.05136. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2106_05136.WeightedGraphSobolev

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Intrinsic Distance and Compact Sobolev Embeddings on Graphs

This module formalizes the sum-norm equivalence, the intrinsic path metric and its completeness,
and the intrinsic-ball compactness criterion of Section 2.1 (Proposition 38 of Mugnolo and
Remark 2.3) of Nouhayla Ait Oussaid, Khalid Akhlil, Sultana Ben Aadi, Mourad El Ouali, and Anand
Srivastav, *Hemivariational Inequalities on Graphs* (`arXiv:2106.05136v1`).

## Main declarations

- `Papers.arxiv_2106_05136.graphW1pSumNorm`, `Papers.arxiv_2106_05136.norm_le_graphW1pSumNorm`,
  `Papers.arxiv_2106_05136.graphW1pSumNorm_le_two_mul_norm`,
  `Papers.arxiv_2106_05136.isCompactSobolevTail_iff_sumNorm`.
- `Papers.arxiv_2106_05136.distRho`, `Papers.arxiv_2106_05136.ballRho`,
  `Papers.arxiv_2106_05136.volRho`,
  `Papers.arxiv_2106_05136.bddAbove_inv_ρ_iff_exists_pos_lowerBound`,
  `Papers.arxiv_2106_05136.c_le_distRho_of_ne`, `Papers.arxiv_2106_05136.IntrinsicMetricVertex`,
  `Papers.arxiv_2106_05136.instPseudoMetricSpaceIntrinsicMetricVertex`,
  `Papers.arxiv_2106_05136.instMetricSpaceIntrinsicMetricVertex`,
  `Papers.arxiv_2106_05136.instCompleteSpaceIntrinsicMetricVertex`,
  `Papers.arxiv_2106_05136.WeightedDigraph.finite_ballRho_of_lowerBound`.
- `Papers.arxiv_2106_05136.IsCompactSobolevTail`,
  `Papers.arxiv_2106_05136.ballRho_eq_univ_of_gt_volRho`,
  `Papers.arxiv_2106_05136.isCompactSobolevTail_cond_ii_of_volRho_lt`,
  `Papers.arxiv_2106_05136.isCompactSobolevTail_of_volRho_finite`.
- `Papers.arxiv_2106_05136.isCompactOperator_graphW1pToVertexLp`,
  `Papers.arxiv_2106_05136.isCompactOperator_graphW1p0ToVertexLp`,
  `Papers.arxiv_2106_05136.isCompactOperator_w0ToVertexL2`.
- `Papers.arxiv_2106_05136.natPathGraph`,
  `Papers.arxiv_2106_05136.not_denseRange_graphW1pToVertexLp_top`,
  `Papers.arxiv_2106_05136.counterexample_remark23_compactness`.

## Source correspondence

- Section 2.1 (`main.tex`, line 209): Sobolev sum norm
  $\|\varphi\|_{\mathsf{W}^{1,p}} = \|\varphi\|_{\ell^p(\mathsf{V},\mu)} +
  \|\mathcal{I}^T \varphi\|_{\ell^p(\mathsf{E},\rho)}$ (`graphW1pSumNorm`,
  `norm_le_graphW1pSumNorm`, `graphW1pSumNorm_le_two_mul_norm`).
- Section 2.1 (`main.tex`, lines 215–218): intrinsic path distance $\mathrm{dist}_\rho$
  (`distRho`), metric balls $\mathsf{B}_\rho(\mathsf{v}_0, r)$ (`ballRho`), condition
  $1/\rho \in \ell^\infty(\mathsf{E})$ (`bddAbove_inv_ρ_iff_exists_pos_lowerBound`), and complete
  metric space structure on $(\mathsf{V}, \mathrm{dist}_\rho)$ (`IntrinsicMetricVertex`,
  `instMetricSpaceIntrinsicMetricVertex`, `instCompleteSpaceIntrinsicMetricVertex`).
- Section 2.1 (`main.tex`, lines 219–234, equation ``): Proposition 38(2) of Mugnolo
  (`IsCompactSobolevTail`, `isCompactSobolevTail_iff_sumNorm`,
  `isCompactOperator_graphW1pToVertexLp`, `isCompactOperator_w0ToVertexL2`) and Remark 2.3
  (`finite_ballRho_of_lowerBound`, `ballRho_eq_univ_of_gt_volRho`,
  `isCompactSobolevTail_of_volRho_finite`, `counterexample_remark23_compactness`).

## Formalization Notes

- Statement discrepancy in Section 2.1 (`main.tex`, line 220, `arXiv:2106.05136v1`): line 220
  writes that $\mathsf{W}^{1,p}_{\rho,\mu}(\mathsf{V})$ is densely and continuously embedded in
  $\ell^p(\mathsf{V}, \mu)$ "for all $1 \le p \le \infty$" (whereas line 235 and Proposition 38(1)
  of Mugnolo restrict density to $1 \le p < \infty$, formalized in
  `denseRange_graphW1pToVertexLp`). At $p = \infty$, dense embedding fails on `natPathGraph`
  (`not_denseRange_graphW1pToVertexLp_top`).
- Statement discrepancy in Section 2.1, Remark 2.3(1) (`main.tex`, line 231, `arXiv:2106.05136v1`):
  on a locally finite graph whose edge weight $\rho$ is uniformly bounded below away from $0$,
  every intrinsic metric ball $\mathsf{B}_\rho(\mathsf{v}, r)$ is indeed finite
  (`WeightedDigraph.finite_ballRho_of_lowerBound`), fulfilling condition (i) of Proposition 38(2).
  However, the additional clause "and in particular (2.1) holds" does not follow from a positive
  lower bound on $\rho$ and $\mu(\mathsf{V}) < \infty$ alone: on `natPathGraph` ($\mathsf{V} =
  \mathbb{N}$ with unit-weight nearest-neighbor edges and $\mu(n) = (n + 1)^{-2}$), all standing
  assumptions and $\rho \equiv 1$ hold, yet the unit-ball tail condition (2.1) fails for $p = 2$
  and `w0ToVertexL2 natPathGraph` is not a compact operator
  (`counterexample_remark23_compactness`). Moreover, Remark 2.3(2) (`main.tex`, line 232) holds on
  any connected graph with $\mathrm{vol}_\rho(\mathsf{G}) = \sum_{\mathsf{e}} \rho(\mathsf{e}) <
  \infty$ because every vertex lies in $\mathsf{B}_\rho(\mathsf{v}_0, r)$ once $r >
  \mathrm{vol}_\rho(\mathsf{G})$ (`ballRho_eq_univ_of_gt_volRho`,
  `isCompactSobolevTail_of_volRho_finite`).
-/

public section

noncomputable section

open Filter NormedSpace Set Topology
open scoped ENNReal NNReal InnerProductSpace

universe u

namespace Papers.arxiv_2106_05136

variable {V : Type u}

/-! ### Sobolev Sum Norm and Equivalence -/

/-- Explicit sum norm `‖φ‖_{ℓ^p(V,μ)} + ‖ℐᵀ φ‖_{ℓ^p(E,ρ)}` on `GraphW1p G p`. -/
def graphW1pSumNorm (G : WeightedDigraph V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : GraphW1p G p) : ℝ :=
  ‖graphW1pToVertexLp G p u‖ + ‖graphW1pDiffLp G p u‖

/-- Product `ℓ^p` Sobolev norm is bounded above by the sum norm `graphW1pSumNorm G p u`. -/
theorem norm_le_graphW1pSumNorm {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : GraphW1p G p) : ‖u‖ ≤ graphW1pSumNorm G p u := by
  let x : VertexLp G p := graphW1pToVertexLp G p u
  let y : EdgeLp G p := graphW1pDiffLp G p u
  have hdecomp : u.val.1 =
      WithLp.toLp p (x, (0 : EdgeLp G p)) + WithLp.toLp p ((0 : VertexLp G p), y) :=
    (WithLp.ext_iff p).mpr (Prod.ext (by change u.val.1.fst = x + 0; rw [add_zero]; rfl)
      (by change u.val.1.snd = 0 + y; rw [zero_add]; rfl))
  have hnorm_inl : ∀ {A B : Type u} [NormedAddCommGroup A] [NormedAddCommGroup B] (a : A),
      ‖WithLp.toLp p (a, (0 : B))‖ = ‖a‖ := fun {A B} _ _ a ↦ by
    rcases eq_or_ne p ⊤ with rfl | hp
    · rw [WithLp.prod_norm_eq_sup]; simp
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
      rw [WithLp.prod_norm_eq_add hp0]
      change (‖a‖ ^ p.toReal + ‖(0 : B)‖ ^ p.toReal) ^ (1 / p.toReal) = ‖a‖
      rw [norm_zero, Real.zero_rpow hp0.ne', add_zero,
        ← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hy : ‖WithLp.toLp p ((0 : VertexLp G p), y)‖ = ‖y‖ := by
    rcases eq_or_ne p ⊤ with rfl | hp
    · rw [WithLp.prod_norm_eq_sup]; simp
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
      rw [WithLp.prod_norm_eq_add hp0]
      change (‖(0 : VertexLp G p)‖ ^ p.toReal + ‖y‖ ^ p.toReal) ^ (1 / p.toReal) = ‖y‖
      rw [norm_zero, Real.zero_rpow hp0.ne', zero_add,
        ← Real.rpow_mul (norm_nonneg y), mul_one_div_cancel hp0.ne', Real.rpow_one]
  calc ‖u‖ = ‖u.val.1‖ := by rw [GraphW1p.norm_def, Submodule.norm_coe]
    _ ≤ ‖WithLp.toLp p (x, (0 : EdgeLp G p))‖ + ‖WithLp.toLp p ((0 : VertexLp G p), y)‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ = graphW1pSumNorm G p u := by rw [hnorm_inl x, hy]; rfl

/-- The sum norm `graphW1pSumNorm G p u` is at most `2 * ‖u‖`. -/
theorem graphW1pSumNorm_le_two_mul_norm {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : GraphW1p G p) : graphW1pSumNorm G p u ≤ 2 * ‖u‖ := by
  unfold graphW1pSumNorm
  linarith [norm_graphW1pToVertexLp_le u, norm_graphW1pDiffLp_le u]

/-! ### Intrinsic Path Distance and Metric Completeness -/

/-- Intrinsic `ρ`-weighted path distance `dist_ρ(v, w)` on a weighted digraph `G`. -/
def distRho (G : WeightedDigraph V) (v w : V) : ℝ :=
  sInf (Set.range (WeightedDigraph.DirWalk.rhoLength : G.DirWalk v w → ℝ))

/-- Open intrinsic metric ball `B_ρ(v₀, r)` of radius `r` centered at `v₀`. -/
def ballRho (G : WeightedDigraph V) (v₀ : V) (r : ℝ) : Set V :=
  {w : V | Nonempty (G.DirWalk v₀ w) ∧ distRho G v₀ w < r}

/-- Total edge volume `vol_ρ(G) = ∑' e : G.edgeSet, G.ρ e`. -/
def volRho (G : WeightedDigraph V) : ℝ := ∑' e : G.edgeSet, G.ρ e

/-- Nonnegativity of `distRho G v w`. -/
theorem distRho_nonneg (G : WeightedDigraph V) (v w : V) : 0 ≤ distRho G v w := by
  unfold distRho
  rcases Set.eq_empty_or_nonempty (Set.range (WeightedDigraph.DirWalk.rhoLength :
      G.DirWalk v w → ℝ)) with he | hne
  · rw [he, Real.sInf_empty]
  · refine le_csInf hne ?_; rintro _ ⟨p, rfl⟩; exact p.rhoLength_nonneg

/-- Zero distance at identical vertices: `distRho G v v = 0`. -/
@[simp] theorem distRho_self (G : WeightedDigraph V) (v : V) : distRho G v v = 0 :=
  le_antisymm (csInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact p.rhoLength_nonneg⟩
    ⟨.nil, WeightedDigraph.DirWalk.rhoLength_nil v⟩) (distRho_nonneg G v v)

/-- Every directed walk `p : G.DirWalk v w` bounds `distRho G v w ≤ p.rhoLength`. -/
theorem distRho_le_rhoLength {G : WeightedDigraph V} {v w : V} (p : G.DirWalk v w) :
    distRho G v w ≤ p.rhoLength :=
  csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact q.rhoLength_nonneg⟩ ⟨p, rfl⟩

/-- Symmetry `distRho G v w = distRho G w v` when `G.IsSymmetricEdges`. -/
theorem distRho_symm {G : WeightedDigraph V} (hsymm : G.IsSymmetricEdges) (v w : V) :
    distRho G v w = distRho G w v := by
  have hset : Set.range (WeightedDigraph.DirWalk.rhoLength : G.DirWalk v w → ℝ) =
      Set.range (WeightedDigraph.DirWalk.rhoLength : G.DirWalk w v → ℝ) := by
    ext x; constructor <;> (rintro ⟨p, rfl⟩; exact ⟨p.reverse hsymm, p.rhoLength_reverse hsymm⟩)
  simp [distRho, hset]

/-- Triangle inequality for `distRho`. -/
theorem distRho_triangle {G : WeightedDigraph V} {u v w : V}
    (huv : Nonempty (G.DirWalk u v)) (hvw : Nonempty (G.DirWalk v w)) :
    distRho G u w ≤ distRho G u v + distRho G v w := by
  obtain ⟨p₀⟩ := huv; obtain ⟨q₀⟩ := hvw
  have hne₁ : (Set.range (WeightedDigraph.DirWalk.rhoLength : G.DirWalk u v → ℝ)).Nonempty :=
    ⟨p₀.rhoLength, p₀, rfl⟩
  have hne₂ : (Set.range (WeightedDigraph.DirWalk.rhoLength : G.DirWalk v w → ℝ)).Nonempty :=
    ⟨q₀.rhoLength, q₀, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_lt_of_csInf_lt hne₁
    (show distRho G u v < distRho G u v + ε / 2 by linarith)
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt hne₂
    (show distRho G v w < distRho G v w + ε / 2 by linarith)
  calc distRho G u w ≤ (p.append q).rhoLength := distRho_le_rhoLength (p.append q)
    _ = p.rhoLength + q.rhoLength := p.rhoLength_append q
    _ ≤ distRho G u v + distRho G v w + ε := by linarith

/-- On a connected graph, `ballRho G v₀ r = {w : V | distRho G v₀ w < r}`. -/
theorem ballRho_eq_of_isConnected {G : WeightedDigraph V} (hconn : G.IsConnected)
    (v₀ : V) (r : ℝ) : ballRho G v₀ r = {w : V | distRho G v₀ w < r} := by
  ext w; simp [ballRho, hconn.2 v₀ w]

/-- Boundedness of `e ↦ 1 / G.ρ e` (`1 / ρ ∈ ℓ^∞(E)`) is equivalent to a uniform positive lower
bound on `G.ρ`. -/
theorem bddAbove_inv_ρ_iff_exists_pos_lowerBound (G : WeightedDigraph V) :
    BddAbove (Set.range fun e : G.edgeSet ↦ 1 / G.ρ e) ↔
      ∃ c > 0, ∀ e : G.edgeSet, c ≤ G.ρ e := by
  constructor
  · rintro ⟨M, hM⟩
    let M' : ℝ := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine ⟨1 / M', by positivity, fun e ↦ ?_⟩
    have he : 1 / G.ρ e ≤ M' := (hM ⟨e, rfl⟩).trans (le_max_left M 1)
    have hρ0 : 0 < G.ρ e := G.ρ_pos e
    rw [div_le_iff₀ hM']
    have h1 : 1 ≤ M' * G.ρ e := by
      have := (div_le_iff₀ hρ0).mp he
      linarith
    linarith
  · rintro ⟨c, hc0, hρ⟩
    refine ⟨1 / c, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact one_div_le_one_div_of_le hc0 (hρ e)

/-- Under a uniform lower bound `c ≤ G.ρ e`, any two distinct vertices joined by a directed walk
satisfy `c ≤ distRho G v w`. -/
theorem c_le_distRho_of_ne {G : WeightedDigraph V} {c : ℝ}
    (hρ : ∀ e : G.edgeSet, c ≤ G.ρ e) {v w : V} (hvw : v ≠ w)
    (hwalk : Nonempty (G.DirWalk v w)) : c ≤ distRho G v w := by
  obtain ⟨p₀⟩ := hwalk
  refine le_csInf ⟨p₀.rhoLength, p₀, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  cases p with
  | nil => exact absurd rfl hvw
  | cons he q =>
    rw [WeightedDigraph.DirWalk.rhoLength_cons]
    linarith [hρ ⟨(_, _), he⟩, q.rhoLength_nonneg]

/-- Vertex carrier equipped with the intrinsic path distance `distRho G`. -/
structure IntrinsicMetricVertex (G : WeightedDigraph V) where
  /-- Wraps a vertex `v : V` into `IntrinsicMetricVertex G`. -/
  ofVertex ::
  /-- Underlying vertex in `V`. -/
  toVertex : V

@[ext] theorem IntrinsicMetricVertex.ext {G : WeightedDigraph V}
    {x y : IntrinsicMetricVertex G} (h : x.toVertex = y.toVertex) : x = y := by
  cases x; cases y; congr

/-- Pseudometric space structure on `IntrinsicMetricVertex G` induced by `distRho G` on a
connected graph with symmetric edges. -/
instance instPseudoMetricSpaceIntrinsicMetricVertex {G : WeightedDigraph V}
    [Fact G.IsConnected] [Fact G.IsSymmetricEdges] :
    PseudoMetricSpace (IntrinsicMetricVertex G) where
  dist x y := distRho G x.toVertex y.toVertex
  dist_self x := distRho_self G x.toVertex
  dist_comm x y := distRho_symm Fact.out x.toVertex y.toVertex
  dist_triangle x y z :=
    distRho_triangle ((Fact.out : G.IsConnected).2 x.toVertex y.toVertex)
      ((Fact.out : G.IsConnected).2 y.toVertex z.toVertex)

@[simp] theorem IntrinsicMetricVertex.dist_eq {G : WeightedDigraph V}
    [Fact G.IsConnected] [Fact G.IsSymmetricEdges] (x y : IntrinsicMetricVertex G) :
    dist x y = distRho G x.toVertex y.toVertex := rfl

/-- Metric space structure on `IntrinsicMetricVertex G` when `G.ρ` has a positive uniform lower
bound (`1 / ρ ∈ ℓ^∞(E)`). -/
instance instMetricSpaceIntrinsicMetricVertex {G : WeightedDigraph V}
    [Fact G.IsConnected] [Fact G.IsSymmetricEdges]
    [Fact (∃ c > 0, ∀ e : G.edgeSet, c ≤ G.ρ e)] :
    MetricSpace (IntrinsicMetricVertex G) where
  eq_of_dist_eq_zero {x y} hxy := by
    by_contra hne
    have hne_v : x.toVertex ≠ y.toVertex := fun h ↦ hne (IntrinsicMetricVertex.ext h)
    obtain ⟨c, hc0, hρ⟩ := (Fact.out : ∃ c > 0, ∀ e : G.edgeSet, c ≤ G.ρ e)
    have hle := c_le_distRho_of_ne hρ hne_v
      ((Fact.out : G.IsConnected).2 x.toVertex y.toVertex)
    change distRho G x.toVertex y.toVertex = 0 at hxy
    linarith

/-- Completeness of the intrinsic metric space `IntrinsicMetricVertex G` when `G.ρ` has a positive
uniform lower bound (`1 / ρ ∈ ℓ^∞(E)`). -/
instance instCompleteSpaceIntrinsicMetricVertex {G : WeightedDigraph V}
    [Fact G.IsConnected] [Fact G.IsSymmetricEdges]
    [Fact (∃ c > 0, ∀ e : G.edgeSet, c ≤ G.ρ e)] :
    CompleteSpace (IntrinsicMetricVertex G) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨c, hc0, hρ⟩ := (Fact.out : ∃ c > 0, ∀ e : G.edgeSet, c ≤ G.ρ e)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu c hc0
  refine ⟨u N, ?_⟩
  have hev : ∀ᶠ n in atTop, u n = u N := by
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    by_contra hne
    have hne_v : (u n).toVertex ≠ (u N).toVertex := fun h ↦ hne (IntrinsicMetricVertex.ext h)
    have hge : c ≤ dist (u n) (u N) :=
      c_le_distRho_of_ne hρ hne_v
        ((Fact.out : G.IsConnected).2 (u n).toVertex (u N).toVertex)
    have hlt : dist (u n) (u N) < c := hN n hn N le_rfl
    linarith
  exact tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm)

private theorem dirWalk_decomp_last {G : WeightedDigraph V} :
    ∀ {a b : V} (q : G.DirWalk a b) (m : ℕ), q.stepCount ≤ m + 1 →
      a = b ∨ ∃ z : V, (∃ q₁ : G.DirWalk a z, q₁.stepCount ≤ m) ∧ (z, b) ∈ G.edgeSet
  | _, _, .nil, _, _ => Or.inl rfl
  | a, _, .cons he q', m, hm => by
    cases q' with
    | nil => exact Or.inr ⟨a, ⟨.nil, Nat.zero_le m⟩, he⟩
    | cons he₂ q₂ =>
      rcases m with _ | m'
      · simp at hm
      · have hle : (WeightedDigraph.DirWalk.cons he₂ q₂).stepCount ≤ m' + 1 := by
          simp at hm ⊢; omega
        rcases dirWalk_decomp_last (WeightedDigraph.DirWalk.cons he₂ q₂) m' hle with
          rfl | ⟨z, ⟨q₁, hq₁⟩, hzb⟩
        · exact Or.inr ⟨a, ⟨.nil, Nat.zero_le _⟩, he⟩
        · exact Or.inr ⟨z, ⟨.cons he q₁, Nat.succ_le_succ hq₁⟩, hzb⟩

/-- If `G` is outward locally finite and `G.ρ` is uniformly bounded below by `c > 0`, then every
intrinsic metric ball `ballRho G v₀ r` is finite. -/
theorem WeightedDigraph.finite_ballRho_of_lowerBound {G : WeightedDigraph V}
    (hout : G.IsOutLocallyFinite) {c : ℝ} (hc0 : 0 < c) (hρ : ∀ e : G.edgeSet, c ≤ G.ρ e)
    (v₀ : V) (r : ℝ) : (ballRho G v₀ r).Finite := by
  have hout_fin : ∀ u : V, {w : V | (u, w) ∈ G.edgeSet}.Finite := fun u ↦ by
    have ht := (hout u).tendsto_cofinite_zero.eventually (gt_mem_nhds (half_pos hc0))
    have hef : {e : G.edgeSet | ¬ etaPlus u e * G.ρ e < c / 2}.Finite := eventually_cofinite.mp ht
    refine (hef.image (fun e : G.edgeSet ↦ e.1.2)).subset fun w hw ↦ ?_
    refine ⟨⟨(u, w), hw⟩, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, not_lt]
    have heq : etaPlus u (⟨(u, w), hw⟩ : G.edgeSet) = 1 := etaPlus_of_eq rfl
    have hge : c ≤ G.ρ ⟨(u, w), hw⟩ := hρ ⟨(u, w), hw⟩
    rw [heq, one_mul]; linarith
  have hstep_fin : ∀ k : ℕ, {w : V | ∃ p : G.DirWalk v₀ w, p.stepCount ≤ k}.Finite := by
    intro k; induction k with
    | zero =>
      refine (Set.finite_singleton v₀).subset ?_
      rintro w ⟨p, hp⟩; cases p with
      | nil => rfl
      | cons _ _ => simp at hp
    | succ k ih =>
      let S := {w : V | ∃ p : G.DirWalk v₀ w, p.stepCount ≤ k}
      have hU : (S ∪ ⋃ u ∈ S, {w : V | (u, w) ∈ G.edgeSet}).Finite :=
        ih.union (ih.biUnion fun u _ ↦ hout_fin u)
      refine hU.subset ?_
      rintro w ⟨p, hp⟩
      rcases dirWalk_decomp_last p k hp with rfl | ⟨z, ⟨q₁, hq₁⟩, hzw⟩
      · exact Or.inl ⟨.nil, Nat.zero_le k⟩
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨z, ⟨q₁, hq₁⟩, hzw⟩)
  obtain ⟨K, hK⟩ := exists_nat_gt ((max r 0 + c) / c)
  refine (hstep_fin K).subset fun w ⟨⟨p₀⟩, hw⟩ ↦ ?_
  have hne : (Set.range (WeightedDigraph.DirWalk.rhoLength : G.DirWalk v₀ w → ℝ)).Nonempty :=
    ⟨p₀.rhoLength, p₀, rfl⟩
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_lt_of_csInf_lt hne
    (show distRho G v₀ w < distRho G v₀ w + c by linarith)
  refine ⟨p, ?_⟩
  have hmul : (p.stepCount : ℝ) * c < (K : ℝ) * c := by
    have h1 := p.stepCount_mul_le_rhoLength hρ
    have h2 : max r 0 + c < (K : ℝ) * c := (div_lt_iff₀ hc0).mp hK
    linarith [le_max_left r 0]
  have hlt_cast : (p.stepCount : ℝ) < (K : ℝ) := lt_of_mul_lt_mul_right hmul hc0.le
  exact (Nat.cast_lt.mp hlt_cast).le

/-! ### Intrinsic-Ball Tail Condition and Compact Embeddings -/

/-- Intrinsic-ball uniform tail smallness condition: for every `ε > 0` there exist `v₀ : V` and
`r > 0` with `(ballRho G v₀ r).Finite` and uniform `μ`-weighted `p`-th power tail bound
`< ε ^ p.toReal` over the unit ball of `GraphW1p G p`. -/
def IsCompactSobolevTail (G : WeightedDigraph V) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ ε > 0, ∃ v₀ : V, ∃ r > 0, (ballRho G v₀ r).Finite ∧
    ∀ φ : GraphW1p G p, ‖φ‖ ≤ 1 →
      ∑' w : ↑(ballRho G v₀ r)ᶜ, |φ w.1| ^ p.toReal * G.μ w.1 < ε ^ p.toReal

/-- Equivalence of `IsCompactSobolevTail G p` between the product `ℓ^p` unit ball `‖φ‖ ≤ 1` and
the sum-norm unit ball `graphW1pSumNorm G p φ ≤ 1`. -/
theorem isCompactSobolevTail_iff_sumNorm (G : WeightedDigraph V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsCompactSobolevTail G p ↔
      ∀ ε > 0, ∃ v₀ : V, ∃ r > 0, (ballRho G v₀ r).Finite ∧
        ∀ φ : GraphW1p G p, graphW1pSumNorm G p φ ≤ 1 →
          ∑' w : ↑(ballRho G v₀ r)ᶜ, |φ w.1| ^ p.toReal * G.μ w.1 < ε ^ p.toReal := by
  constructor
  · intro htail ε hε
    obtain ⟨v₀, r, hr, hfin, hbound⟩ := htail ε hε
    exact ⟨v₀, r, hr, hfin, fun φ hφ ↦ hbound φ ((norm_le_graphW1pSumNorm φ).trans hφ)⟩
  · intro hsum ε hε
    rcases eq_or_ne p ⊤ with rfl | hp
    · obtain ⟨v₀, r, hr, hfin, hbound⟩ := hsum ε hε
      refine ⟨v₀, r, hr, hfin, fun φ _ ↦ ?_⟩
      have h0 : graphW1pSumNorm G ⊤ 0 ≤ 1 := by simp [graphW1pSumNorm]
      simpa using hbound 0 h0
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
      obtain ⟨v₀, r, hr, hfin, hbound⟩ := hsum (ε / 2) (half_pos hε)
      refine ⟨v₀, r, hr, hfin, fun φ hφ ↦ ?_⟩
      let ψ : GraphW1p G p := (1 / 2 : ℝ) • φ
      have hψ : graphW1pSumNorm G p ψ ≤ 1 := by
        have hsmul : graphW1pSumNorm G p ψ = (1 / 2 : ℝ) * graphW1pSumNorm G p φ := by
          simp only [graphW1pSumNorm, ψ, map_smul, norm_smul, Real.norm_eq_abs]
          norm_num; ring
        linarith [graphW1pSumNorm_le_two_mul_norm φ]
      have hlt := hbound ψ hψ
      have hscale : (∑' w : ↑(ballRho G v₀ r)ᶜ, |ψ w.1| ^ p.toReal * G.μ w.1) =
          (1 / 2 : ℝ) ^ p.toReal *
            ∑' w : ↑(ballRho G v₀ r)ᶜ, |φ w.1| ^ p.toReal * G.μ w.1 := by
        rw [← tsum_mul_left]
        congr 1; ext w
        simp only [ψ, GraphW1p.smul_apply, abs_mul]
        rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
          Real.mul_rpow (by positivity) (abs_nonneg _), mul_assoc]
      have hrhs : (ε / 2) ^ p.toReal = (1 / 2 : ℝ) ^ p.toReal * ε ^ p.toReal := by
        rw [show ε / 2 = (1 / 2 : ℝ) * ε by ring, Real.mul_rpow (by positivity) hε.le]
      rw [hscale, hrhs] at hlt
      exact lt_of_mul_lt_mul_left hlt (by positivity)

/-- On a connected graph `G` with `Summable G.ρ`, `ballRho G v₀ r = Set.univ` whenever
`volRho G < r`. -/
theorem ballRho_eq_univ_of_gt_volRho {G : WeightedDigraph V} (hconn : G.IsConnected)
    (hρ : Summable G.ρ) (v₀ : V) {r : ℝ} (hr : volRho G < r) :
    ballRho G v₀ r = Set.univ := by
  ext w; simp only [ballRho, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  obtain ⟨p₀⟩ := hconn.2 v₀ w
  obtain ⟨q, hnd, _⟩ := p₀.exists_nodup_edges_le
  refine ⟨⟨q⟩, lt_of_le_of_lt ?_ hr⟩
  have hle : q.rhoLength ≤ volRho G := q.rhoLength_le_tsum_of_nodup hρ hnd
  exact (distRho_le_rhoLength q).trans hle

/-- On any connected graph with `Summable G.ρ`, the exterior tail sum over `(ballRho G v₀ r)ᶜ`
vanishes and hence is strictly less than `ε ^ p.toReal` whenever `volRho G < r` and `0 < ε`. -/
theorem isCompactSobolevTail_cond_ii_of_volRho_lt {G : WeightedDigraph V} (hconn : G.IsConnected)
    (hρ : Summable G.ρ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (v₀ : V) {r : ℝ}
    (hr : volRho G < r) {ε : ℝ} (hε : 0 < ε) (φ : GraphW1p G p) :
    ∑' w : ↑(ballRho G v₀ r)ᶜ, |φ w.1| ^ p.toReal * G.μ w.1 < ε ^ p.toReal := by
  have huniv := ballRho_eq_univ_of_gt_volRho hconn hρ v₀ hr
  have : IsEmpty ↑(ballRho G v₀ r)ᶜ := by simp [huniv]
  rw [tsum_empty]; exact Real.rpow_pos_of_pos hε _

/-- Full `IsCompactSobolevTail` when `G` is connected, `Summable G.ρ`, and intrinsic balls are
finite. -/
theorem isCompactSobolevTail_of_volRho_finite {G : WeightedDigraph V} (hconn : G.IsConnected)
    (hρ : Summable G.ρ) (hfin : ∀ v₀ : V, ∀ r > 0, (ballRho G v₀ r).Finite)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] : IsCompactSobolevTail G p := by
  intro ε hε
  obtain ⟨v₀⟩ := hconn.1
  have hv0 : 0 ≤ volRho G := tsum_nonneg fun e ↦ G.ρ_nonneg e
  refine ⟨v₀, volRho G + 1, by linarith, hfin v₀ (volRho G + 1) (by linarith), fun φ _ ↦ ?_⟩
  exact isCompactSobolevTail_cond_ii_of_volRho_lt hconn hρ v₀ (by linarith) hε φ

private def vertexFiniteProjTerm [DecidableEq V] (G : WeightedDigraph V) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (v : V) : VertexLp G p →L[ℝ] VertexLp G p :=
  ((weightedLpEquivLp V G.μ G.μ_pos p).symm.toLinearIsometry.toContinuousLinearMap.comp
    (lp.singleContinuousLinearMap ℝ (fun _ : V ↦ ℝ) p v)).comp
    ((lp.evalCLM ℝ (fun _ : V ↦ ℝ) p v).comp
      (weightedLpEquivLp V G.μ G.μ_pos p).toLinearIsometry.toContinuousLinearMap)

private lemma vertexFiniteProjTerm_toLp [DecidableEq V] (G : WeightedDigraph V) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (v : V) (f : VertexLp G p) :
    (vertexFiniteProjTerm G p v f).toLp = lp.single (E := fun _ : V ↦ ℝ) p v (f.toLp v) := by
  ext w; simp [vertexFiniteProjTerm]

private def vertexFiniteProj [DecidableEq V] (G : WeightedDigraph V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Finset V) : VertexLp G p →L[ℝ] VertexLp G p :=
  ∑ v ∈ F, vertexFiniteProjTerm G p v

private lemma vertexFiniteProj_toLp_apply [DecidableEq V] (G : WeightedDigraph V) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (F : Finset V) (f : VertexLp G p) (w : V) :
    (vertexFiniteProj G p F f).toLp w = if w ∈ F then f.toLp w else 0 := by
  rw [vertexFiniteProj, _root_.sum_apply]
  have hmap : ∀ s : Finset V, (∑ v ∈ s, vertexFiniteProjTerm G p v f).toLp =
      ∑ v ∈ s, lp.single (E := fun _ : V ↦ ℝ) p v (f.toLp v) := by
    intro s; induction s using Finset.cons_induction with
    | empty => rfl
    | cons a t hat ih =>
      rw [Finset.sum_cons, WeightedLp.toLp_add, vertexFiniteProjTerm_toLp, ih, Finset.sum_cons]
  rw [hmap F, lp.coeFn_sum, Finset.sum_apply]
  have hsing : ∀ v ∈ F,
      ((lp.single (E := fun _ : V ↦ ℝ) p v (f.toLp v) : lp (fun _ : V ↦ ℝ) p) : V → ℝ) w =
        if v = w then f.toLp w else 0 := by
    intro v _; rw [lp.coeFn_single, Pi.single_apply]
    by_cases h : w = v
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hsing, Finset.sum_ite_eq' F w]

private lemma isCompactOperator_vertexFiniteProj [DecidableEq V] (G : WeightedDigraph V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Finset V) :
    IsCompactOperator (vertexFiniteProj G p F) := by
  let b : V → VertexLp G p := fun v ↦ (weightedLpEquivLp V G.μ G.μ_pos p).symm (lp.single p v 1)
  have hsub : LinearMap.range (vertexFiniteProj G p F : VertexLp G p →ₗ[ℝ] VertexLp G p) ≤
      Submodule.span ℝ (b '' (F : Set V)) := by
    rintro _ ⟨f, rfl⟩
    change (∑ v ∈ F, vertexFiniteProjTerm G p v) f ∈ Submodule.span ℝ (b '' (F : Set V))
    rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun v hv ↦ ?_
    have heq : vertexFiniteProjTerm G p v f = (f.toLp v) • b v := by
      apply WeightedLp.toLp_injective
      rw [vertexFiniteProjTerm_toLp, WeightedLp.toLp_smul]
      change lp.single (E := fun _ : V ↦ ℝ) p v (f.toLp v) =
        (f.toLp v) • lp.single (E := fun _ : V ↦ ℝ) p v (1 : ℝ)
      ext w
      simp [lp.coeFn_single, Pi.single_apply]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)
  have hfin_span : FiniteDimensional ℝ (Submodule.span ℝ (b '' (F : Set V))) :=
    FiniteDimensional.span_of_finite ℝ (Set.Finite.image b F.finite_toSet)
  have hfin_mod : Module.Finite ℝ
      (LinearMap.range (vertexFiniteProj G p F : VertexLp G p →ₗ[ℝ] VertexLp G p)) :=
    Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
  exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin_mod)

/-- For `1 ≤ p < ⊤`, if `IsCompactSobolevTail G p` holds, then `graphW1pToVertexLp G p` is a
compact operator. -/
theorem isCompactOperator_graphW1pToVertexLp {G : WeightedDigraph V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (htail : IsCompactSobolevTail G p) :
    IsCompactOperator (graphW1pToVertexLp G p) := by
  classical
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hex : ∀ k : ℕ, ∃ T : GraphW1p G p →L[ℝ] VertexLp G p,
      IsCompactOperator T ∧ ‖graphW1pToVertexLp G p - T‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨v₀, r, -, hfin, hbound⟩ := htail ε hε
    let F : Finset V := hfin.toFinset
    refine ⟨(vertexFiniteProj G p F).comp (graphW1pToVertexLp G p),
      (isCompactOperator_vertexFiniteProj G p F).comp_clm _, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun u ↦ ?_
    by_cases hu0 : ‖u‖ = 0
    · simp [norm_eq_zero.mp hu0]
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      let u₁ : GraphW1p G p := (‖u‖⁻¹ : ℝ) • u
      have hu₁_norm : ‖u₁‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      have hrem : ‖(graphW1pToVertexLp G p - (vertexFiniteProj G p F).comp
          (graphW1pToVertexLp G p)) u₁‖ ^ p.toReal =
          ∑' w : ↑(ballRho G v₀ r)ᶜ, |u₁ w.1| ^ p.toReal * G.μ w.1 := by
        let g := (graphW1pToVertexLp G p - (vertexFiniteProj G p F).comp
          (graphW1pToVertexLp G p)) u₁
        rw [← g.norm_toLp, lp.norm_rpow_eq_tsum hp0]
        have hterm : ∀ v : V, ‖g.toLp v‖ ^ p.toReal =
            (ballRho G v₀ r)ᶜ.indicator (fun x ↦ |u₁ x| ^ p.toReal * G.μ x) v := by
          intro v
          have hsub_toLp : g.toLp v =
              (graphW1pToVertexLp G p u₁).toLp v -
                (vertexFiniteProj G p F (graphW1pToVertexLp G p u₁)).toLp v := rfl
          rw [hsub_toLp, vertexFiniteProj_toLp_apply]
          by_cases hv : v ∈ ballRho G v₀ r
          · have hvF : v ∈ F := hfin.mem_toFinset.mpr hv
            simp [hv, hvF, Real.zero_rpow hp0.ne']
          · have hvF : v ∉ F := fun h ↦ hv (hfin.mem_toFinset.mp h)
            simp only [hvF, ↓reduceIte, sub_zero, Set.indicator_of_mem (Set.mem_compl hv)]
            exact (abs_toLp_rpow_eq hp (graphW1pToVertexLp G p u₁) v).trans rfl
        simp_rw [hterm]
        exact (tsum_subtype (ballRho G v₀ r)ᶜ (fun x ↦ |u₁ x| ^ p.toReal * G.μ x)).symm
      have hlt := hrem.trans_lt (hbound u₁ hu₁_norm)
      have hnorm_u₁ : ‖(graphW1pToVertexLp G p - (vertexFiniteProj G p F).comp
          (graphW1pToVertexLp G p)) u₁‖ ≤ ε := by
        by_contra hnot; push Not at hnot
        exact (not_lt_of_ge (Real.rpow_le_rpow hε.le hnot.le hp0.le)) hlt
      have heq_u : u = ‖u‖ • u₁ := by simp [u₁, smul_smul, mul_inv_cancel₀ hu_pos.ne']
      calc ‖(graphW1pToVertexLp G p - (vertexFiniteProj G p F).comp
              (graphW1pToVertexLp G p)) u‖
          = ‖‖u‖ • (graphW1pToVertexLp G p - (vertexFiniteProj G p F).comp
              (graphW1pToVertexLp G p)) u₁‖ := by rw [← map_smul, ← heq_u]
        _ = ‖u‖ * ‖(graphW1pToVertexLp G p - (vertexFiniteProj G p F).comp
              (graphW1pToVertexLp G p)) u₁‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu_pos]
        _ ≤ ε * ‖u‖ := by linarith [mul_le_mul_of_nonneg_left hnorm_u₁ hu_pos.le]
  choose T hT_comp hT_dist using hex
  refine isCompactOperator_of_tendsto (l := atTop) (F := T) ?_ (Eventually.of_forall hT_comp)
  refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine (hT_dist k).trans_lt ?_
  have h1 : 1 / δ < (k : ℝ) + 1 := by
    have : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    linarith
  exact (div_lt_iff₀ (by positivity)).mpr (((div_lt_iff₀ hδ).mp h1).trans_eq (mul_comm _ _))

/-- Compactness of `graphW1p0ToVertexLp hG p` under `IsCompactSobolevTail G p`. -/
theorem isCompactOperator_graphW1p0ToVertexLp {G : WeightedDigraph V} (hG : G.IsLocallyFinite)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (htail : IsCompactSobolevTail G p) :
    IsCompactOperator (graphW1p0ToVertexLp hG p) :=
  (isCompactOperator_graphW1pToVertexLp hp htail).comp_clm _

/-- Compactness of `w0ToVertexL2 G : GraphW0 G →L[ℝ] VertexL2 G` under
`IsCompactSobolevTail G 2`. -/
theorem isCompactOperator_w0ToVertexL2 {G : WeightedDigraph V} [Fact G.IsLocallyFinite]
    (htail : IsCompactSobolevTail G 2) : IsCompactOperator (w0ToVertexL2 G) :=
  isCompactOperator_graphW1p0ToVertexLp Fact.out (by norm_num) htail

/-! ### Infinite Path-Graph Counterexamples -/

/-- Infinite bidirectional nearest-neighbor path graph on `ℕ` with `ρ ≡ 1` and `μ(n) = (n+1)⁻²`. -/
def natPathGraph : WeightedDigraph ℕ where
  edgeSet := {p : ℕ × ℕ | p.2 = p.1 + 1 ∨ p.1 = p.2 + 1}
  ρ _ := 1
  μ n := 1 / ((n : ℝ) + 1) ^ 2
  ρ_pos _ := zero_lt_one
  μ_pos n := by positivity
  ρ_symm _ _ := rfl

private lemma natPathGraph_isLocallyFinite : natPathGraph.IsLocallyFinite := by
  rw [natPathGraph.isLocallyFinite_unweighted_iff (fun _ ↦ rfl)]
  intro v
  let S : Finset (ℕ × ℕ) := {(v, v + 1), (v + 1, v), (v, v - 1), (v - 1, v)}
  refine (S.finite_toSet.preimage Subtype.coe_injective.injOn).subset fun e he ↦ ?_
  rcases e with ⟨⟨a, b⟩, hab⟩
  have hab' : b = a + 1 ∨ a = b + 1 := hab
  have he' : a = v ∨ b = v := he
  change (a, b) ∈ (S : Set (ℕ × ℕ))
  simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases he' with rfl | rfl <;> rcases hab' with rfl | rfl <;> omega

/-- `Fact` instance recording local finiteness of `natPathGraph`. -/
instance instFactIsLocallyFiniteNatPathGraph : Fact natPathGraph.IsLocallyFinite :=
  ⟨natPathGraph_isLocallyFinite⟩

private lemma natPathGraph_hasFiniteVertexMeasure : natPathGraph.HasFiniteVertexMeasure := by
  refine ((Real.summable_one_div_nat_add_rpow 1 2).mpr one_lt_two).congr fun n ↦ ?_
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  simp [natPathGraph, abs_of_pos hpos]

private lemma natPathGraph_isConnected : natPathGraph.IsConnected := by
  have hup : ∀ a k : ℕ, Nonempty (natPathGraph.DirWalk a (a + k)) := by
    intro a k; induction k with
    | zero => exact ⟨.nil⟩
    | succ k ih => obtain ⟨p⟩ := ih; exact ⟨p.append (.single (Or.inl rfl))⟩
  have hdown : ∀ a k : ℕ, Nonempty (natPathGraph.DirWalk (a + k) a) := by
    intro a k; induction k with
    | zero => exact ⟨.nil⟩
    | succ k ih => obtain ⟨p⟩ := ih; exact ⟨.cons (Or.inr rfl) p⟩
  refine ⟨⟨0⟩, fun v w ↦ ?_⟩
  by_cases hle : v ≤ w
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; exact hup v k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hle); exact hdown w k

/-- Non-density of `graphW1pToVertexLp natPathGraph ⊤` in `VertexLp natPathGraph ⊤` (`p = ∞`),
showing that the finiteness hypothesis `p ≠ ⊤` in `denseRange_graphW1pToVertexLp` is essential. -/
theorem not_denseRange_graphW1pToVertexLp_top :
    ¬ DenseRange (graphW1pToVertexLp natPathGraph ⊤) := by
  intro hdense
  let f : VertexLp natPathGraph ⊤ :=
    ⟨⟨fun _ : ℕ ↦ (1 : ℝ), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩⟩
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp (hdense f) (1 / 2) (by norm_num)
  let D : ℝ := ‖graphW1pDiffLp natPathGraph ⊤ φ‖
  have hD0 : 0 ≤ D := norm_nonneg _
  have hstep : ∀ n : ℕ, |φ n| ≤ |φ 0| + (n : ℝ) * D := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      let e : natPathGraph.edgeSet := ⟨(n, n + 1), Or.inl rfl⟩
      have hdiff_le : |φ (n + 1) - φ n| ≤ D := by
        have h1 : ‖(graphW1pDiffLp natPathGraph ⊤ φ).toLp e‖ ≤
            ‖(graphW1pDiffLp natPathGraph ⊤ φ).toLp‖ :=
          lp.norm_apply_le_norm ENNReal.top_ne_zero (graphW1pDiffLp natPathGraph ⊤ φ).toLp e
        rw [Real.norm_eq_abs, WeightedLp.toLp_apply_eq_mul, lpScaleWeight_top,
          graphW1pDiffLp_apply, diffOp_apply, WeightedLp.norm_toLp] at h1
        have hρ1 : natPathGraph.ρ e = 1 := rfl
        simpa [e, hρ1] using h1
      have htri : |φ (n + 1)| ≤ |φ (n + 1) - φ n| + |φ n| := by
        simpa using abs_add_le (φ (n + 1) - φ n) (φ n)
      push_cast; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * |φ 0| + 4 * D + 4)
  set x : ℝ := (n : ℝ) + 1
  have h0_nonneg : 0 ≤ |φ 0| := abs_nonneg _
  have hx4 : 4 < x := by dsimp [x]; linarith
  have hφn : |φ n| ≤ x ^ 2 / 2 := by
    have h1 : 4 * |φ 0| ≤ x := by dsimp [x]; linarith
    have h2 : 4 * D ≤ x := by dsimp [x]; linarith
    have h3 : (n : ℝ) ≤ x := by dsimp [x]; linarith
    nlinarith [hstep n]
  let g : VertexLp natPathGraph ⊤ := graphW1pToVertexLp natPathGraph ⊤ φ
  have hg_le : |g.toLp n| ≤ 1 / 2 := by
    rw [WeightedLp.toLp_apply_eq_mul, lpScaleWeight_top, graphW1pToVertexLp_apply]
    have hμ : natPathGraph.μ n = 1 / x ^ 2 := rfl
    rw [hμ, abs_mul, abs_of_pos (by positivity : 0 < 1 / x ^ 2)]
    exact (mul_le_mul_of_nonneg_right hφn (by positivity)).trans_eq (by field_simp)
  have hge_half : (1 / 2 : ℝ) ≤ dist f g := by
    rw [dist_comm, dist_eq_norm, ← WeightedLp.norm_toLp]
    have hcoord : (1 / 2 : ℝ) ≤ ‖(g - f).toLp n‖ := by
      have hsub : (g - f).toLp n = g.toLp n - 1 := rfl
      rw [hsub, Real.norm_eq_abs]
      exact (show (1 / 2 : ℝ) ≤ -(g.toLp n - 1) by linarith [(abs_le.mp hg_le).2]).trans
        (neg_le_abs _)
    exact hcoord.trans (lp.norm_apply_le_norm ENNReal.top_ne_zero (g - f).toLp n)
  linarith

private def tentFinsupp (N : ℕ) : ℕ →₀ ℝ :=
  (Finset.Icc N (3 * N)).sum fun n ↦ Finsupp.single n ((N : ℝ) ^ (-1 / 2 : ℝ) *
    (if n ≤ 2 * N then ((n - N : ℕ) : ℝ) else ((3 * N - n : ℕ) : ℝ)))

private lemma tentFinsupp_apply (N n : ℕ) :
    tentFinsupp N n = if N ≤ n ∧ n ≤ 3 * N then (N : ℝ) ^ (-1 / 2 : ℝ) *
      (if n ≤ 2 * N then ((n - N : ℕ) : ℝ) else ((3 * N - n : ℕ) : ℝ)) else 0 := by
  classical
  rw [tentFinsupp]
  have hf : (∑ m ∈ Finset.Icc N (3 * N), Finsupp.single m ((N : ℝ) ^ (-1 / 2 : ℝ) *
      (if m ≤ 2 * N then ((m - N : ℕ) : ℝ) else ((3 * N - m : ℕ) : ℝ)))) n =
      ∑ m ∈ Finset.Icc N (3 * N), Finsupp.single m ((N : ℝ) ^ (-1 / 2 : ℝ) *
        (if m ≤ 2 * N then ((m - N : ℕ) : ℝ) else ((3 * N - m : ℕ) : ℝ))) n := by
    induction (Finset.Icc N (3 * N)) using Finset.cons_induction with
    | empty => rfl
    | cons a t _ ih => rw [Finset.sum_cons, Finsupp.add_apply, ih, Finset.sum_cons]
  rw [hf]; simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (Finset.Icc N (3 * N)) n]; simp [Finset.mem_Icc]

private lemma tentFinsupp_step_le {N : ℕ} (hN : 1 ≤ N) (a : ℕ) :
    |tentFinsupp N (a + 1) - tentFinsupp N a| ≤
      if N ≤ a ∧ a < 3 * N then (N : ℝ) ^ (-1 / 2 : ℝ) else 0 := by
  have hc : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) := by positivity
  rw [tentFinsupp_apply, tentFinsupp_apply]
  by_cases ha : N ≤ a ∧ a < 3 * N
  · have h1 : N ≤ a + 1 ∧ a + 1 ≤ 3 * N := ⟨by omega, by omega⟩
    have h2 : N ≤ a ∧ a ≤ 3 * N := ⟨ha.1, by omega⟩
    rw [ite_eq_left ha, ite_eq_left h1, ite_eq_left h2, ← mul_sub, abs_mul, abs_of_nonneg hc]
    suffices |(if a + 1 ≤ 2 * N then ((a + 1 - N : ℕ) : ℝ) else ((3 * N - (a + 1) : ℕ) : ℝ)) -
        (if a ≤ 2 * N then ((a - N : ℕ) : ℝ) else ((3 * N - a : ℕ) : ℝ))| ≤ 1 by nlinarith
    split_ifs with g1 g2
    · rw [show a + 1 - N = (a - N) + 1 by omega, Nat.cast_add, Nat.cast_one]; norm_num
    · omega
    · have : a = 2 * N := by omega
      subst this
      rw [show 3 * N - (2 * N + 1) = N - 1 by omega, show 2 * N - N = N by omega,
        Nat.cast_sub hN, Nat.cast_one]; norm_num
    · rw [show 3 * N - a = (3 * N - (a + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]; norm_num
  · rw [ite_eq_right ha]
    have hcases : (a + 1 < N ∧ a < N) ∨ (3 * N < a + 1 ∧ 3 * N < a) ∨
        a + 1 = N ∨ a = 3 * N := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | haN | rfl
    · rw [ite_eq_right (show ¬ (N ≤ a + 1 ∧ a + 1 ≤ 3 * N) by omega),
        ite_eq_right (show ¬ (N ≤ a ∧ a ≤ 3 * N) by omega)]; simp
    · rw [ite_eq_right (show ¬ (N ≤ a + 1 ∧ a + 1 ≤ 3 * N) by omega),
        ite_eq_right (show ¬ (N ≤ a ∧ a ≤ 3 * N) by omega)]; simp
    · rw [ite_eq_left (show N ≤ a + 1 ∧ a + 1 ≤ 3 * N by omega),
        ite_eq_right (show ¬ (N ≤ a ∧ a ≤ 3 * N) by omega),
        ite_eq_left (show a + 1 ≤ 2 * N by omega), haN]; simp
    · rw [ite_eq_right (show ¬ (N ≤ 3 * N + 1 ∧ 3 * N + 1 ≤ 3 * N) by omega),
        ite_eq_left (⟨by omega, le_rfl⟩ : N ≤ 3 * N ∧ 3 * N ≤ 3 * N),
        ite_eq_right (show ¬ (3 * N ≤ 2 * N) by omega)]; simp

private lemma tentW0_norm_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ‖finsuppToW0 natPathGraph (tentFinsupp N)‖ ^ 2 ≤ 7 := by
  let u := finsuppToW0 natPathGraph (tentFinsupp N)
  rw [w0_norm_sq_eq natPathGraph u, weightedL2_norm_sq_eq, weightedL2_norm_sq_eq]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq_rpow : ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num; exact Real.rpow_neg_one N
  have hv_le : (∑' n : ℕ, natPathGraph.μ n * (w0ToVertexL2 natPathGraph u n) ^ 2) ≤ 3 := by
    rw [tsum_eq_sum (s := Finset.Icc N (3 * N)) fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; simp [u, tentFinsupp_apply, hn]]
    have hterm : ∀ n ∈ Finset.Icc N (3 * N),
        natPathGraph.μ n * (w0ToVertexL2 natPathGraph u n) ^ 2 ≤ (N : ℝ)⁻¹ := by
      intro n hn; rw [Finset.mem_Icc] at hn
      have hu_le : |w0ToVertexL2 natPathGraph u n| ≤ (N : ℝ) ^ (-1 / 2 : ℝ) * (N : ℝ) := by
        simp only [graphW1p0ToVertexLp_apply, u, finsuppToW0_apply, tentFinsupp_apply, hn, and_self,
          ↓reduceIte, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        split_ifs <;> (rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (by omega : _ ≤ N))
      have hsq : (w0ToVertexL2 natPathGraph u n) ^ 2 ≤ (N : ℝ) := by
        have hle_abs : |w0ToVertexL2 natPathGraph u n| ≤ |(N : ℝ) ^ (-1 / 2 : ℝ) * (N : ℝ)| :=
          hu_le.trans (le_abs_self _)
        have h1 : (w0ToVertexL2 natPathGraph u n) ^ 2 ≤ ((N : ℝ) ^ (-1 / 2 : ℝ) * (N : ℝ)) ^ 2 :=
          sq_le_sq.mpr hle_abs
        calc (w0ToVertexL2 natPathGraph u n) ^ 2
            ≤ ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 * (N : ℝ) ^ 2 := h1.trans_eq (mul_pow _ _ 2)
          _ = (N : ℝ)⁻¹ * (N : ℝ) ^ 2 := by rw [hsq_rpow]
          _ = (N : ℝ) := by field_simp
      have hmu_le : natPathGraph.μ n ≤ 1 / ((N : ℝ) + 1) ^ 2 := by
        simp only [natPathGraph]
        have : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn.1 1
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) this 2)
      calc natPathGraph.μ n * (w0ToVertexL2 natPathGraph u n) ^ 2
          ≤ (1 / ((N : ℝ) + 1) ^ 2) * N :=
            mul_le_mul hmu_le hsq (sq_nonneg _) (by positivity)
        _ ≤ (1 / (N : ℝ) ^ 2) * N := by
            refine mul_le_mul_of_nonneg_right ?_ hNpos.le
            exact one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_left₀ hNpos.le (by linarith) 2)
        _ = (N : ℝ)⁻¹ := by field_simp
    calc ∑ n ∈ Finset.Icc N (3 * N), natPathGraph.μ n * (w0ToVertexL2 natPathGraph u n) ^ 2
        ≤ ∑ _n ∈ Finset.Icc N (3 * N), (N : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = ((Finset.Icc N (3 * N)).card : ℝ) * (N : ℝ)⁻¹ := by simp
      _ = (2 * (N : ℝ) + 1) * (N : ℝ)⁻¹ := by
          have hcard : (Finset.Icc N (3 * N)).card = 2 * N + 1 := by rw [Nat.card_Icc]; omega
          rw [hcard]; push_cast; rfl
      _ ≤ 3 := by rw [← div_eq_mul_inv, div_le_iff₀ hNpos]; linarith
  have he_le : (∑' e : natPathGraph.edgeSet, natPathGraph.ρ e * (w0DiffL2 natPathGraph u e) ^ 2)
      ≤ 4 := by
    classical
    let mkFwd : ∀ a : ℕ, a ∈ Finset.Ico N (3 * N) → natPathGraph.edgeSet :=
      fun a _ ↦ ⟨(a, a + 1), Or.inl rfl⟩
    let mkBwd : ∀ a : ℕ, a ∈ Finset.Ico N (3 * N) → natPathGraph.edgeSet :=
      fun a _ ↦ ⟨(a + 1, a), Or.inr rfl⟩
    let F_E : Finset natPathGraph.edgeSet :=
      (Finset.Ico N (3 * N)).attach.image (fun x ↦ mkFwd x.1 x.2) ∪
        (Finset.Ico N (3 * N)).attach.image (fun x ↦ mkBwd x.1 x.2)
    rw [tsum_eq_sum (s := F_E) fun e he ↦ by
      rcases e with ⟨⟨a, b⟩, hab⟩
      have hdiff0 : tentFinsupp N b - tentFinsupp N a = 0 := by
        rcases hab with hb | ha
        · have hb' : b = a + 1 := hb
          subst hb'
          have hnot : ¬ (N ≤ a ∧ a < 3 * N) := fun ha' ↦ he <| Finset.mem_union_left _ <|
            Finset.mem_image.mpr ⟨⟨a, Finset.mem_Ico.mpr ha'⟩, Finset.mem_attach _ _, rfl⟩
          have hst := tentFinsupp_step_le hN a; rw [ite_eq_right hnot] at hst
          exact abs_nonpos_iff.mp hst
        · have ha' : a = b + 1 := ha
          subst ha'
          have hnot : ¬ (N ≤ b ∧ b < 3 * N) := fun hb' ↦ he <| Finset.mem_union_right _ <|
            Finset.mem_image.mpr ⟨⟨b, Finset.mem_Ico.mpr hb'⟩, Finset.mem_attach _ _, rfl⟩
          have hst := tentFinsupp_step_le hN b; rw [ite_eq_right hnot] at hst
          linarith [abs_nonpos_iff.mp hst]
      simp [u, w0DiffL2_apply, diffOp_apply, finsuppToW0_apply, hdiff0]]
    have hterm_e : ∀ e ∈ F_E,
        natPathGraph.ρ e * (w0DiffL2 natPathGraph u e) ^ 2 ≤ (N : ℝ)⁻¹ := by
      intro e _; rcases e with ⟨⟨a, b⟩, hab⟩
      have habs : |tentFinsupp N b - tentFinsupp N a| ≤ (N : ℝ) ^ (-1 / 2 : ℝ) := by
        rcases hab with hb | ha
        · have hb' : b = a + 1 := hb
          subst hb'
          refine (tentFinsupp_step_le hN a).trans ?_
          split_ifs
          · exact le_rfl
          · exact Real.rpow_nonneg hNpos.le _
        · have ha' : a = b + 1 := ha
          subst ha'
          rw [abs_sub_comm]; refine (tentFinsupp_step_le hN b).trans ?_
          split_ifs
          · exact le_rfl
          · exact Real.rpow_nonneg hNpos.le _
      have hsq : (w0DiffL2 natPathGraph u ⟨(a, b), hab⟩) ^ 2 ≤ (N : ℝ)⁻¹ := by
        simp only [w0DiffL2_apply, diffOp_apply, u, finsuppToW0_apply]
        have habs' : |tentFinsupp N b - tentFinsupp N a| ≤ |(N : ℝ) ^ (-1 / 2 : ℝ)| :=
          habs.trans (le_abs_self _)
        exact (sq_le_sq.mpr habs').trans_eq hsq_rpow
      simpa [natPathGraph] using hsq
    have hcard_le : F_E.card ≤ 4 * N := by
      calc F_E.card
          ≤ ((Finset.Ico N (3 * N)).attach.image (fun x ↦ mkFwd x.1 x.2)).card +
              ((Finset.Ico N (3 * N)).attach.image (fun x ↦ mkBwd x.1 x.2)).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.Ico N (3 * N)).attach.card + (Finset.Ico N (3 * N)).attach.card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * (Finset.Ico N (3 * N)).card := by rw [Finset.card_attach, two_mul]
        _ = 4 * N := by rw [Nat.card_Ico]; omega
    calc ∑ e ∈ F_E, natPathGraph.ρ e * (w0DiffL2 natPathGraph u e) ^ 2
        ≤ ∑ _e ∈ F_E, (N : ℝ)⁻¹ := Finset.sum_le_sum hterm_e
      _ = (F_E.card : ℝ) * (N : ℝ)⁻¹ := by simp
      _ ≤ (4 * (N : ℝ)) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ = 4 := by field_simp
  linarith

private lemma tentVertexL2_tail_ge {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n < 2 * M) :
    (1 / 144 : ℝ) ≤ ∑' n : {x : ℕ // x ∉ S},
      |(finsuppToW0 natPathGraph (tentFinsupp (2 * M))).1 n.1| ^ (2 : ℝ) *
        natPathGraph.μ n.1 := by
  classical
  set N : ℕ := 2 * M
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hsq_rpow : ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num; exact Real.rpow_neg_one N
  let I : Finset ℕ := Finset.Icc (3 * M) (4 * M)
  have hdisj : ∀ n ∈ I, n ∉ S := fun n hn hmem ↦ by
    have := hS n hmem; rw [Finset.mem_Icc] at hn; omega
  let emb : I ↪ {x : ℕ // x ∉ S} :=
    ⟨fun x ↦ ⟨x.1, hdisj x.1 x.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
  have hsum : Summable (fun n : {x : ℕ // x ∉ S} ↦
      |(finsuppToW0 natPathGraph (tentFinsupp N)).1 n.1| ^ (2 : ℝ) * natPathGraph.μ n.1) := by
    have hs := (weightedL2_summable_sq (w0ToVertexL2 natPathGraph
      (finsuppToW0 natPathGraph (tentFinsupp N)))).subtype (fun x ↦ x ∉ S)
    refine hs.congr fun x ↦ ?_
    change natPathGraph.μ x.1 * ((finsuppToW0 natPathGraph (tentFinsupp N)).1 x.1) ^ 2 = _
    rw [Real.rpow_two, sq_abs, mul_comm]
  have hsub_le := hsum.sum_le_tsum (Finset.univ.map emb) fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (natPathGraph.μ_nonneg _)
  rw [Finset.sum_map] at hsub_le
  have hterm : ∀ x : I, (1 / 72 : ℝ) * (M : ℝ)⁻¹ ≤
      |(finsuppToW0 natPathGraph (tentFinsupp N)).1 (emb x).1| ^ (2 : ℝ) *
        natPathGraph.μ (emb x).1 := by
    rintro ⟨n, hn⟩
    have hn_icc := Finset.mem_Icc.mp hn
    have hsupp : N ≤ n ∧ n ≤ 3 * N := ⟨by omega, by omega⟩
    have hle2N : n ≤ 2 * N := by omega
    have hval_eq : (finsuppToW0 natPathGraph (tentFinsupp N)).1 (emb ⟨n, hn⟩).1 =
        (N : ℝ) ^ (-1 / 2 : ℝ) * ((n - N : ℕ) : ℝ) := by
      rw [show (emb ⟨n, hn⟩).1 = n from rfl, finsuppToW0_apply, tentFinsupp_apply,
        ite_eq_left hsupp, ite_eq_left hle2N]
    rw [hval_eq, Real.rpow_two, sq_abs, mul_pow, hsq_rpow]
    change _ ≤ (N : ℝ)⁻¹ * (((n - N : ℕ) : ℝ)) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)
    have hdiff_ge : (M : ℝ) ≤ ((n - N : ℕ) : ℝ) := by exact_mod_cast (show M ≤ n - N by omega)
    have hdiff_sq : (M : ℝ) ^ 2 ≤ (((n - N : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hMpos.le hdiff_ge 2
    have hmu_ge : 1 / (6 * (M : ℝ)) ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      have hn_le : (n : ℝ) + 1 ≤ 6 * (M : ℝ) := by exact_mod_cast (show n + 1 ≤ 6 * M by omega)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hn_le 2)
    have hN_eq : (N : ℝ) = 2 * (M : ℝ) := by simp [N]
    calc (1 / 72 : ℝ) * (M : ℝ)⁻¹
        = (2 * (M : ℝ))⁻¹ * (M : ℝ) ^ 2 * (1 / (6 * (M : ℝ)) ^ 2) := by field_simp; ring
      _ = (N : ℝ)⁻¹ * (M : ℝ) ^ 2 * (1 / (6 * (M : ℝ)) ^ 2) := by rw [hN_eq]
      _ ≤ (N : ℝ)⁻¹ * (((n - N : ℕ) : ℝ)) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hdiff_sq (by positivity)) hmu_ge
            (by positivity) (by positivity)
  have hcard : (Finset.univ : Finset I).card = M + 1 := by
    rw [Finset.card_univ, Fintype.card_coe, Nat.card_Icc]; omega
  calc (1 / 144 : ℝ)
      ≤ ((M : ℝ) + 1) * ((1 / 72 : ℝ) * (M : ℝ)⁻¹) := by
        have : (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
        calc (1 / 144 : ℝ) ≤ (1 / 72 : ℝ) := by norm_num
          _ = (M : ℝ) * ((1 / 72 : ℝ) * (M : ℝ)⁻¹) := by field_simp
          _ ≤ ((M : ℝ) + 1) * ((1 / 72 : ℝ) * (M : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_right this (by positivity)
    _ = ∑ _x : I, (1 / 72 : ℝ) * (M : ℝ)⁻¹ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; rfl
    _ ≤ ∑ x : I, |(finsuppToW0 natPathGraph (tentFinsupp N)).1 (emb x).1| ^ (2 : ℝ) *
          natPathGraph.μ (emb x).1 := Finset.sum_le_sum fun x _ ↦ hterm x
    _ ≤ _ := hsub_le

/-- On `natPathGraph`, connectedness, local finiteness, finite total vertex measure `μ(ℕ) < ∞`,
and `1 ≤ ρ` all hold (so every intrinsic ball `ballRho natPathGraph v₀ r` is finite), yet
`IsCompactSobolevTail natPathGraph 2` fails and `w0ToVertexL2 natPathGraph` is not a compact
operator. -/
theorem counterexample_remark23_compactness :
    natPathGraph.IsConnected ∧
      natPathGraph.IsLocallyFinite ∧
      natPathGraph.HasFiniteVertexMeasure ∧
      (∀ e : natPathGraph.edgeSet, 1 ≤ natPathGraph.ρ e) ∧
      (∀ v₀ : ℕ, ∀ r : ℝ, (ballRho natPathGraph v₀ r).Finite) ∧
      ¬ IsCompactSobolevTail natPathGraph 2 ∧
      ¬ IsCompactOperator (w0ToVertexL2 natPathGraph) := by
  refine ⟨natPathGraph_isConnected, natPathGraph_isLocallyFinite,
    natPathGraph_hasFiniteVertexMeasure, fun _ ↦ le_rfl,
    fun v₀ r ↦ natPathGraph.finite_ballRho_of_lowerBound
      natPathGraph_isLocallyFinite.1 zero_lt_one (fun _ ↦ le_rfl) v₀ r, ?_, ?_⟩
  · intro htail
    set ε : ℝ := 1 / 40
    obtain ⟨v₀, r, -, hfin, hbound⟩ := htail ε (by positivity)
    let S : Finset ℕ := hfin.toFinset
    let M : ℕ := S.sup id + 1
    have hM : 1 ≤ M := Nat.le_add_left 1 _
    have hS : ∀ n ∈ S, n < 2 * M := fun n hn ↦ by
      have : n ≤ S.sup id := Finset.le_sup (f := id) hn
      dsimp [M]; omega
    let u₀ : GraphW0 natPathGraph := finsuppToW0 natPathGraph (tentFinsupp (2 * M))
    let φ : GraphW1p natPathGraph 2 := (1 / 3 : ℝ) • u₀.1
    have hφ_norm : ‖φ‖ ≤ 1 := by
      have hsq := tentW0_norm_sq_le (N := 2 * M) (by omega)
      have hu₀_norm : ‖u₀‖ ≤ 3 := by
        by_contra hlt; push Not at hlt
        have : (9 : ℝ) < ‖u₀‖ ^ 2 := by nlinarith
        linarith
      change ‖(1 / 3 : ℝ) • u₀.1‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 3)]
      change (1 / 3 : ℝ) * ‖u₀‖ ≤ 1
      linarith
    have hlt := hbound φ hφ_norm
    have hge := tentVertexL2_tail_ge hM S hS
    have hrel : ∑' w : ↑(ballRho natPathGraph v₀ r)ᶜ,
        |φ w.1| ^ (2 : ℝ≥0∞).toReal * natPathGraph.μ w.1 =
        (1 / 9 : ℝ) * ∑' n : {x : ℕ // x ∉ S},
          |u₀.1 n.1| ^ (2 : ℝ) * natPathGraph.μ n.1 := by
      rw [ENNReal.toReal_ofNat, ← tsum_mul_left]
      have hset : (ballRho natPathGraph v₀ r)ᶜ = (S : Set ℕ)ᶜ := by ext x; simp [S]
      have hsub1 : (∑' w : ↑(ballRho natPathGraph v₀ r)ᶜ, |φ w.1| ^ (2 : ℝ) * natPathGraph.μ w.1) =
          ∑' x : ℕ, (ballRho natPathGraph v₀ r)ᶜ.indicator
            (fun y ↦ |φ y| ^ (2 : ℝ) * natPathGraph.μ y) x :=
        tsum_subtype (ballRho natPathGraph v₀ r)ᶜ (fun y ↦ |φ y| ^ (2 : ℝ) * natPathGraph.μ y)
      have hsub2 :
          (∑' n : {x : ℕ // x ∉ S}, (1 / 9 : ℝ) * (|u₀.1 n.1| ^ (2 : ℝ) * natPathGraph.μ n.1)) =
            ∑' x : ℕ, (S : Set ℕ)ᶜ.indicator
              (fun y ↦ (1 / 9 : ℝ) * (|u₀.1 y| ^ (2 : ℝ) * natPathGraph.μ y)) x :=
        tsum_subtype (S : Set ℕ)ᶜ (fun y ↦ (1 / 9 : ℝ) * (|u₀.1 y| ^ (2 : ℝ) * natPathGraph.μ y))
      rw [hsub1, hsub2, hset]
      congr 1; ext x
      by_cases hx : x ∈ (S : Set ℕ)ᶜ
      · simp only [Set.indicator_of_mem hx, φ, GraphW1p.smul_apply, abs_mul, Real.rpow_two]
        have hsq9 : |(1 / 3 : ℝ)| ^ 2 = 1 / 9 := by norm_num
        rw [mul_pow, hsq9]; ring
      · simp [Set.indicator_of_notMem hx]
    rw [hrel, ENNReal.toReal_ofNat, Real.rpow_two] at hlt
    have : ε ^ 2 = 1 / 1600 := by norm_num [ε]
    linarith
  · intro hcomp
    let seq : ℕ → GraphW0 natPathGraph := fun k ↦
      finsuppToW0 natPathGraph (tentFinsupp (2 * (k + 1)))
    have hbdd : ∀ k, ‖seq k‖ ≤ 3 := fun k ↦ by
      have hsq := tentW0_norm_sq_le (N := 2 * (k + 1)) (by omega)
      by_contra hlt; push Not at hlt
      have : (9 : ℝ) < ‖seq k‖ ^ 2 := by nlinarith
      linarith
    obtain ⟨y, subseq, hmono, hconv⟩ := hcomp.exists_subseq_tendsto hbdd
    have hy0 : y = 0 := by
      ext n; rw [WeightedLp.zero_apply]
      have hpt : Tendsto (fun j ↦ w0ToVertexL2 natPathGraph (seq (subseq j)) n)
          atTop (𝓝 (y n)) := by
        have ht := ((weightedLpEvalCLM natPathGraph.μ_pos 2 n).continuous.tendsto y).comp hconv
        simpa [Function.comp_def] using ht
      have hev0 : ∀ᶠ j in atTop, w0ToVertexL2 natPathGraph (seq (subseq j)) n = 0 := by
        refine Filter.eventually_atTop.mpr ⟨n + 1, fun j hj ↦ ?_⟩
        have hsub_ge : n + 1 ≤ subseq j := hj.trans (hmono.id_le j)
        have hnot : ¬ (2 * (subseq j + 1) ≤ n ∧ n ≤ 3 * (2 * (subseq j + 1))) := by omega
        simp [seq, tentFinsupp_apply, hnot]
      exact tendsto_nhds_unique hpt (tendsto_const_nhds.congr' (hev0.mono fun _ hj ↦ hj.symm))
    subst hy0
    have hnorm0 : Tendsto (fun j ↦ ‖w0ToVertexL2 natPathGraph (seq (subseq j))‖ ^ 2)
        atTop (𝓝 0) := by
      have hn : Tendsto (fun j ↦ ‖w0ToVertexL2 natPathGraph (seq (subseq j))‖) atTop (𝓝 0) := by
        simpa [norm_zero] using hconv.norm
      simpa using hn.pow 2
    have hge_const : ∀ j : ℕ,
        (1 / 144 : ℝ) ≤ ‖w0ToVertexL2 natPathGraph (seq (subseq j))‖ ^ 2 := by
      intro j
      have htail := tentVertexL2_tail_ge (M := subseq j + 1) (by omega) ∅ (by simp)
      rw [weightedL2_norm_sq_eq]
      refine htail.trans (le_of_eq ?_)
      have hcompl_eq : (∑' n : {x : ℕ // x ∉ (∅ : Finset ℕ)},
          |(seq (subseq j)).1 n.1| ^ (2 : ℝ) * natPathGraph.μ n.1) =
          ∑' n : ↑(∅ : Set ℕ)ᶜ, |(seq (subseq j)).1 n.1| ^ (2 : ℝ) * natPathGraph.μ n.1 := by
        let eqv : {x : ℕ // x ∉ (∅ : Finset ℕ)} ≃ ↑(∅ : Set ℕ)ᶜ :=
          { toFun := fun x ↦ ⟨x.1, by simp⟩
            invFun := fun x ↦ ⟨x.1, by simp⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact eqv.tsum_eq (fun n ↦ |(seq (subseq j)).1 n.1| ^ (2 : ℝ) * natPathGraph.μ n.1)
      rw [hcompl_eq]
      have heq_univ :
          (∑' n : ↑(∅ : Set ℕ)ᶜ, |(seq (subseq j)).1 n.1| ^ (2 : ℝ) * natPathGraph.μ n.1) =
            ∑' x : ℕ, |(seq (subseq j)).1 x| ^ (2 : ℝ) * natPathGraph.μ x := by
        have hsub_c := tsum_subtype (∅ : Set ℕ)ᶜ
          (fun x ↦ |(seq (subseq j)).1 x| ^ (2 : ℝ) * natPathGraph.μ x)
        simpa [compl_empty] using hsub_c
      rw [heq_univ]
      congr 1; ext x
      rw [Real.rpow_two, sq_abs, mul_comm]; rfl
    have hlim_ge : (1 / 144 : ℝ) ≤ 0 := ge_of_tendsto' hnorm0 hge_const
    norm_num at hlim_ge

end Papers.arxiv_2106_05136

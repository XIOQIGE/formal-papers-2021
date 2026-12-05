module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreenivas Gollapudi, Guru Guruganesh,
   Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, Jon Schneider, "Contextual
   Recommendations and Low-Regret Cutting-Plane Algorithms", arXiv:2106.04819 (v1),
   https://arxiv.org/abs/2106.04819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.OrderClosed

/-!
# Core Problem Definitions for Contextual Recommendation and Cutting-Plane Regret

This module formalizes the mathematical models, oracle definitions, knowledge-set trajectories,
and regret functionals from Sreenivas Gollapudi, Guru Guruganesh, Kostas Kollias, Pasin
Manurangsi, Renato Paes Leme, and Jon Schneider, *Contextual Recommendations and Low-Regret
Cutting-Plane Algorithms* (`arXiv:2106.04819v1`), on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2106_04819.unitBall`, `Papers.arxiv_2106_04819.unitSphere`,
  `Papers.arxiv_2106_04819.halfspaceCut`
- `Papers.arxiv_2106_04819.bestResponseSet`, `Papers.arxiv_2106_04819.optUtility`
- `Papers.arxiv_2106_04819.knowledgeSetSeq`, `Papers.arxiv_2106_04819.IsValidStrongOracle`,
  `Papers.arxiv_2106_04819.weakOracleResponse`, `Papers.arxiv_2106_04819.cuttingPlaneRegret`,
  `Papers.arxiv_2106_04819.cuttingPlaneHistory`, `Papers.arxiv_2106_04819.cuttingPlaneQuery`,
  `Papers.arxiv_2106_04819.cuttingPlaneResponse`,
  `Papers.arxiv_2106_04819.expectedCuttingPlaneRegretUniform`,
  `Papers.arxiv_2106_04819.expectedCuttingPlaneRegret`
- `Papers.arxiv_2106_04819.contextualRecRegret`, `Papers.arxiv_2106_04819.responseRegion`
- `Papers.arxiv_2106_04819.listRoundLoss`, `Papers.arxiv_2106_04819.listRecRegret`,
  `Papers.arxiv_2106_04819.IsValidLocalFeedback`, `Papers.arxiv_2106_04819.localRecRegret`,
  `Papers.arxiv_2106_04819.expectedLocalRecRegret`

## Source correspondence

- `model.tex`:
  - Unit ball, unit sphere, halfspaces (`model.tex:3, 19, 26`): `unitBall`, `unitSphere`,
    `halfspaceCut`.
  - Contextual recommendation, best responses, and region partition (`model.tex:5-13`):
    `bestResponseSet`, `optUtility`, `contextualRecRegret`, `responseRegion`,
    `responseRegion_convex`, `responseRegion_union`, `responseRegion_disjoint_interior`,
    `responseRegion_eq_inter_halfspace`.
  - Cutting-plane problem and weak separation oracles (`model.tex:17-22`):
    `knowledgeSetSeq`, `IsValidStrongOracle`, `weakOracleResponse`, `weakOracleResponse_valid`,
    `cuttingPlaneRegret`.
- `list-contextual-selection.tex:115-120`:
  `listRoundLoss`, `listRecRegret`.
- `contextual-search-not-worse.tex:9-11`:
  `IsValidLocalFeedback`, `localRecRegret`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_04819

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Unit ball, unit sphere, and halfspace cuts -/

section Geometry

/-- The closed Euclidean unit ball `{w : EuclideanSpace ℝ (Fin d) | ‖w‖ ≤ 1}`. -/
noncomputable def unitBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
theorem unitBall_def (d : ℕ) :
    unitBall d = Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by rfl
@[simp, grind =] theorem mem_unitBall_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ unitBall d ↔ ‖w‖ ≤ 1 := by simp [unitBall]

/-- The closed Euclidean unit ball `unitBall d` is convex. -/
theorem convex_unitBall (d : ℕ) : Convex ℝ (unitBall d) := by
  rw [unitBall_def]; exact convex_closedBall 0 1
/-- The closed Euclidean unit ball `unitBall d` is compact. -/
theorem isCompact_unitBall (d : ℕ) : IsCompact (unitBall d) := by
  rw [unitBall_def]; exact isCompact_closedBall 0 1
/-- The closed Euclidean unit ball `unitBall d` is closed. -/
theorem isClosed_unitBall (d : ℕ) : IsClosed (unitBall d) := by
  rw [unitBall_def]; exact Metric.isClosed_closedBall
/-- The closed Euclidean unit ball `unitBall d` is a full-dimensional convex body. -/
theorem isConvexBody_unitBall (d : ℕ) : Convex.IsConvexBody (unitBall d) := by
  rw [unitBall_def]; exact Convex.isConvexBody_closedBall 0 zero_lt_one

/-- The Euclidean unit sphere `{u : EuclideanSpace ℝ (Fin d) | ‖u‖ = 1}`. -/
noncomputable def unitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
theorem unitSphere_def (d : ℕ) :
    unitSphere d = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by rfl
@[simp, grind =] theorem mem_unitSphere_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ unitSphere d ↔ ‖u‖ = 1 := by simp [unitSphere]
/-- The Euclidean unit sphere `unitSphere d` is nonempty whenever `d ≠ 0`. -/
theorem unitSphere_nonempty (d : ℕ) [NeZero d] : (unitSphere d).Nonempty := by
  refine ⟨EuclideanSpace.single 0 1, ?_⟩; simp [PiLp.norm_single]

/-- Any two points in `unitBall d` lie at Euclidean distance at most `2`. -/
theorem norm_sub_le_two_of_mem_unitBall {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitBall d) (hy : y ∈ unitBall d) : ‖x - y‖ ≤ 2 := by
  rw [mem_unitBall_iff] at hx hy
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 1 + 1 := add_le_add hx hy
    _ = 2 := by norm_num

/-- Closed halfspace `{w | 0 ≤ ⟪w - p, v⟫_ℝ}` passing through `p` with normal `v`. -/
def halfspaceCut {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | 0 ≤ ⟪w - p, v⟫_ℝ}
theorem halfspaceCut_def {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) :
    halfspaceCut p v = {w | 0 ≤ ⟪w - p, v⟫_ℝ} := by rfl
@[simp, grind =] theorem mem_halfspaceCut_iff {d : ℕ} {p v w : EuclideanSpace ℝ (Fin d)} :
    w ∈ halfspaceCut p v ↔ 0 ≤ ⟪w - p, v⟫_ℝ := by rfl

/-- Every closed halfspace `halfspaceCut p v` is convex. -/
theorem convex_halfspaceCut {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (halfspaceCut p v) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_halfspaceCut_iff] at hw₁ hw₂ ⊢
  have hlin : a • w₁ + b • w₂ - p = a • (w₁ - p) + b • (w₂ - p) := by
    rw [smul_sub, smul_sub]
    calc a • w₁ + b • w₂ - p = a • w₁ + b • w₂ - (a + b) • p := by rw [hab, one_smul]
      _ = a • w₁ - a • p + (b • w₂ - b • p) := by rw [add_smul]; abel
  rw [hlin, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg ha hw₁) (mul_nonneg hb hw₂)

/-- Every closed halfspace `halfspaceCut p v` is topologically closed. -/
theorem isClosed_halfspaceCut {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) :
    IsClosed (halfspaceCut p v) := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w - p, v⟫_ℝ) :=
    (continuous_id.sub continuous_const).inner continuous_const
  simpa [halfspaceCut_def] using isClosed_le continuous_const hcont

end Geometry

/-! ### 2. Best-response sets and optimal utility -/

section BestResponse

/-- The best-response set `{x ∈ X | ∀ y ∈ X, ⟪y, w⟫_ℝ ≤ ⟪x, w⟫_ℝ}` for weight vector `w`. -/
def bestResponseSet {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ X | ∀ y ∈ X, ⟪y, w⟫_ℝ ≤ ⟪x, w⟫_ℝ}
theorem bestResponseSet_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) :
    bestResponseSet X w = {x ∈ X | ∀ y ∈ X, ⟪y, w⟫_ℝ ≤ ⟪x, w⟫_ℝ} := by rfl
@[simp, grind =] theorem mem_bestResponseSet_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {w x : EuclideanSpace ℝ (Fin d)} :
    x ∈ bestResponseSet X w ↔ x ∈ X ∧ ∀ y ∈ X, ⟪y, w⟫_ℝ ≤ ⟪x, w⟫_ℝ := by rfl

/-- Optimal utility `sup_{x ∈ X} ⟪x, w⟫_ℝ` over an action set `X`. -/
noncomputable def optUtility {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) : ℝ := sSup ((fun x ↦ ⟪x, w⟫_ℝ) '' X)
theorem optUtility_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) :
    optUtility X w = sSup ((fun x ↦ ⟪x, w⟫_ℝ) '' X) := by rfl

/-- Every nonempty compact action set admits a best response for any weight `w`. -/
theorem bestResponseSet_nonempty_of_isCompact {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXc : IsCompact X) (hXne : X.Nonempty) (w : EuclideanSpace ℝ (Fin d)) :
    (bestResponseSet X w).Nonempty := by
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, w⟫_ℝ) X :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨x, hx, hmax⟩ := hXc.exists_isMaxOn hXne hcont
  exact ⟨x, mem_bestResponseSet_iff.mpr ⟨hx, fun y hy ↦ hmax hy⟩⟩

/-- Every finite nonempty `Finset` of actions admits an element in `bestResponseSet`. -/
theorem exists_mem_bestResponseSet_finset {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : X.Nonempty) (w : EuclideanSpace ℝ (Fin d)) :
    ∃ x ∈ X, x ∈ bestResponseSet (X : Set (EuclideanSpace ℝ (Fin d))) w := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image X (fun y ↦ ⟪y, w⟫_ℝ) hX
  exact ⟨x, hx, mem_bestResponseSet_iff.mpr ⟨hx, fun y hy ↦ hmax y hy⟩⟩

end BestResponse

/-! ### 3. Cutting-plane problem: knowledge sets, separation oracles, and regret -/
section CuttingPlane

/-- Sequential knowledge set `K_t` starting at `K_0 = unitBall d` and intersecting with
`halfspaceCut (p t) (v t)` at each round. -/
noncomputable def knowledgeSetSeq {d : ℕ} (p v : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → Set (EuclideanSpace ℝ (Fin d))
  | 0 => unitBall d
  | t + 1 => knowledgeSetSeq p v t ∩ halfspaceCut (p t) (v t)
@[simp] theorem knowledgeSetSeq_zero {d : ℕ} (p v : ℕ → EuclideanSpace ℝ (Fin d)) :
    knowledgeSetSeq p v 0 = unitBall d := by rfl
@[simp] theorem knowledgeSetSeq_succ {d : ℕ} (p v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    knowledgeSetSeq p v (t + 1) = knowledgeSetSeq p v t ∩ halfspaceCut (p t) (v t) := by rfl

/-- Every knowledge set `knowledgeSetSeq p v t` is contained in `unitBall d`. -/
theorem knowledgeSetSeq_subset_unitBall {d : ℕ} (p v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    knowledgeSetSeq p v t ⊆ unitBall d := by
  induction t with | zero => simp | succ t ih => exact inter_subset_left.trans ih

/-- The sequence of knowledge sets `knowledgeSetSeq p v` is antitone in the round index. -/
theorem knowledgeSetSeq_antitone {d : ℕ} (p v : ℕ → EuclideanSpace ℝ (Fin d)) :
    Antitone (knowledgeSetSeq p v) := antitone_nat_of_succ_le fun _ ↦ inter_subset_left

/-- Every knowledge set `knowledgeSetSeq p v t` is convex. -/
theorem knowledgeSetSeq_convex {d : ℕ} (p v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Convex ℝ (knowledgeSetSeq p v t) := by
  induction t with
  | zero => simpa using convex_unitBall d
  | succ t ih => exact ih.inter (convex_halfspaceCut (p t) (v t))

/-- Every knowledge set `knowledgeSetSeq p v t` is closed. -/
theorem isClosed_knowledgeSetSeq {d : ℕ} (p v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    IsClosed (knowledgeSetSeq p v t) := by
  induction t with
  | zero => simpa using isClosed_unitBall d
  | succ t ih => exact ih.inter (isClosed_halfspaceCut (p t) (v t))

/-- Every knowledge set `knowledgeSetSeq p v t` is compact. -/
theorem knowledgeSetSeq_compact {d : ℕ} (p v : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    IsCompact (knowledgeSetSeq p v t) :=
  (isCompact_unitBall d).of_isClosed_subset (isClosed_knowledgeSetSeq p v t)
    (knowledgeSetSeq_subset_unitBall p v t)

/-- A hidden vector `wStar ∈ unitBall d` remains in `knowledgeSetSeq p v t` whenever every prior
separation inequality `0 ≤ ⟪wStar - p s, v s⟫_ℝ` (`s < t`) holds. -/
theorem mem_knowledgeSetSeq {d : ℕ} {p v : ℕ → EuclideanSpace ℝ (Fin d)}
    {wStar : EuclideanSpace ℝ (Fin d)} {t : ℕ} (hw : wStar ∈ unitBall d)
    (hcut : ∀ s < t, 0 ≤ ⟪wStar - p s, v s⟫_ℝ) : wStar ∈ knowledgeSetSeq p v t := by
  induction t with
  | zero => exact hw
  | succ t ih =>
    rw [knowledgeSetSeq_succ, mem_inter_iff, mem_halfspaceCut_iff]
    exact ⟨ih fun s hs ↦ hcut s (Nat.lt_succ_of_lt hs), hcut t (Nat.lt_succ_self t)⟩

/-- Validity of a strong separation oracle `oracle` relative to hidden point `wStar`. -/
def IsValidStrongOracle {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d))
    (oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ p ∈ unitBall d, oracle p ∈ unitSphere d ∧ 0 ≤ ⟪wStar - p, oracle p⟫_ℝ
@[simp, grind =] theorem isValidStrongOracle_iff {d : ℕ} {wStar : EuclideanSpace ℝ (Fin d)}
    {oracle : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsValidStrongOracle wStar oracle ↔
      ∀ p ∈ unitBall d, oracle p ∈ unitSphere d ∧ 0 ≤ ⟪wStar - p, oracle p⟫_ℝ := by rfl

/-- Weak separation oracle response given pre-committed direction `u`. -/
noncomputable def weakOracleResponse {d : ℕ}
    (wStar u p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if 0 ≤ ⟪wStar - p, u⟫_ℝ then u else -u
theorem weakOracleResponse_def {d : ℕ} (wStar u p : EuclideanSpace ℝ (Fin d)) :
    weakOracleResponse wStar u p = if 0 ≤ ⟪wStar - p, u⟫_ℝ then u else -u := by rfl

/-- Whenever `u ∈ unitSphere d`, `weakOracleResponse wStar u p` lies in `unitSphere d`. -/
theorem weakOracleResponse_mem_sphere {d : ℕ} {wStar u p : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ unitSphere d) : weakOracleResponse wStar u p ∈ unitSphere d := by
  rw [weakOracleResponse_def]; split_ifs <;> simpa using hu

/-- `weakOracleResponse wStar u p` satisfies `0 ≤ ⟪wStar - p, v⟫_ℝ`. -/
theorem weakOracleResponse_nonneg_inner {d : ℕ} (wStar u p : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪wStar - p, weakOracleResponse wStar u p⟫_ℝ := by
  rw [weakOracleResponse_def]; split_ifs with h
  · exact h
  · rw [inner_neg_right]; linarith

/-- Every weak separation oracle with unit direction `u` is a valid strong separation oracle. -/
theorem weakOracleResponse_valid {d : ℕ} {wStar u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ unitSphere d) : IsValidStrongOracle wStar (weakOracleResponse wStar u) :=
  fun p _ ↦ ⟨weakOracleResponse_mem_sphere hu, weakOracleResponse_nonneg_inner wStar u p⟩

/-- Cutting-plane regret `∑ t < T, ⟪wStar - p t, v t⟫_ℝ` over `T` rounds. -/
noncomputable def cuttingPlaneRegret {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d))
    (p v : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, ⟪wStar - p t, v t⟫_ℝ
theorem cuttingPlaneRegret_def {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d))
    (p v : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    cuttingPlaneRegret wStar p v T = ∑ t ∈ Finset.range T, ⟪wStar - p t, v t⟫_ℝ := by rfl

section Algorithms
variable {d : ℕ}
  (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
  (oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- History generated by running deterministic cutting-plane query rule `alg` against an
adaptive oracle `oracle`. -/
def cuttingPlaneHistory : ℕ → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  | 0 => []
  | t + 1 =>
    let hist := cuttingPlaneHistory t; let p := alg hist; hist ++ [(p, oracle hist p)]
@[simp] theorem cuttingPlaneHistory_zero : cuttingPlaneHistory alg oracle 0 = [] := by rfl
@[simp] theorem cuttingPlaneHistory_succ (t : ℕ) :
    cuttingPlaneHistory alg oracle (t + 1) = cuttingPlaneHistory alg oracle t ++
      [(alg (cuttingPlaneHistory alg oracle t),
        oracle (cuttingPlaneHistory alg oracle t) (alg (cuttingPlaneHistory alg oracle t)))] := by
  rfl

/-- Query point `p_t` produced by `alg` against `oracle` at round `t`. -/
def cuttingPlaneQuery (t : ℕ) : EuclideanSpace ℝ (Fin d) := alg (cuttingPlaneHistory alg oracle t)
theorem cuttingPlaneQuery_def (t : ℕ) :
    cuttingPlaneQuery alg oracle t = alg (cuttingPlaneHistory alg oracle t) := by rfl

/-- Oracle response `v_t` returned to `alg` by `oracle` at round `t`. -/
def cuttingPlaneResponse (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  oracle (cuttingPlaneHistory alg oracle t) (cuttingPlaneQuery alg oracle t)
theorem cuttingPlaneResponse_def (t : ℕ) :
    cuttingPlaneResponse alg oracle t =
      oracle (cuttingPlaneHistory alg oracle t) (cuttingPlaneQuery alg oracle t) := by rfl
end Algorithms

/-- Uniform expectation `(Fintype.card Ω)⁻¹ * ∑ ω, f ω` on a finite space `Ω`. -/
noncomputable def uniformExpectation {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω
theorem uniformExpectation_def {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    uniformExpectation f = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω := by rfl

/-- Expected cutting-plane regret over a finite uniform probability space `Ω`. -/
noncomputable def expectedCuttingPlaneRegretUniform {d : ℕ} {Ω : Type*} [Fintype Ω]
    (wStar : EuclideanSpace ℝ (Fin d))
    (alg : Ω → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  uniformExpectation fun ω ↦ cuttingPlaneRegret wStar
    (cuttingPlaneQuery (alg ω) oracle) (cuttingPlaneResponse (alg ω) oracle) T

theorem expectedCuttingPlaneRegretUniform_def {d : ℕ} {Ω : Type*} [Fintype Ω]
    (wStar : EuclideanSpace ℝ (Fin d))
    (alg : Ω → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    expectedCuttingPlaneRegretUniform wStar alg oracle T =
      uniformExpectation fun ω ↦ cuttingPlaneRegret wStar
        (cuttingPlaneQuery (alg ω) oracle) (cuttingPlaneResponse (alg ω) oracle) T := by rfl

/-- Expected cutting-plane regret over a probability space `(Ω : Type*) [MeasureSpace Ω]`. -/
noncomputable def expectedCuttingPlaneRegret {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (wStar : EuclideanSpace ℝ (Fin d))
    (alg : Ω → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∫ ω, cuttingPlaneRegret wStar
    (cuttingPlaneQuery (alg ω) oracle) (cuttingPlaneResponse (alg ω) oracle) T
theorem expectedCuttingPlaneRegret_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (wStar : EuclideanSpace ℝ (Fin d))
    (alg : Ω → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    expectedCuttingPlaneRegret wStar alg oracle T =
      ∫ ω, cuttingPlaneRegret wStar
        (cuttingPlaneQuery (alg ω) oracle) (cuttingPlaneResponse (alg ω) oracle) T := by rfl

end CuttingPlane

/-! ### 4. Contextual recommendation and response-region partition -/
section ContextualRecommendation

/-- Contextual recommendation regret `∑ t < T, ⟪xStar t - x t, wStar⟫_ℝ`. -/
noncomputable def contextualRecRegret {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d))
    (xStar x : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, ⟪xStar t - x t, wStar⟫_ℝ
theorem contextualRecRegret_def {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d))
    (xStar x : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    contextualRecRegret wStar xStar x T = ∑ t ∈ Finset.range T, ⟪xStar t - x t, wStar⟫_ℝ := by rfl

/-- Response region `{w ∈ K | x ∈ bestResponseSet X w}` where `x` is optimal in `X`. -/
def responseRegion {d : ℕ} (K X : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w ∈ K | x ∈ bestResponseSet X w}
theorem responseRegion_def {d : ℕ} (K X : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    responseRegion K X x = {w ∈ K | x ∈ bestResponseSet X w} := by rfl
@[simp, grind =] theorem mem_responseRegion_iff {d : ℕ} {K X : Set (EuclideanSpace ℝ (Fin d))}
    {x w : EuclideanSpace ℝ (Fin d)} :
    w ∈ responseRegion K X x ↔ w ∈ K ∧ x ∈ X ∧ ∀ y ∈ X, ⟪y, w⟫_ℝ ≤ ⟪x, w⟫_ℝ := by rfl

/-- Property 1 (`model.tex:10`): each response region is convex whenever `K` is convex. -/
theorem responseRegion_convex {d : ℕ} {K X : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex ℝ K) (x : EuclideanSpace ℝ (Fin d)) : Convex ℝ (responseRegion K X x) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_responseRegion_iff] at hw₁ hw₂ ⊢
  refine ⟨hK hw₁.1 hw₂.1 ha hb hab, hw₁.2.1, fun y hy ↦ ?_⟩
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (hw₁.2.2 y hy) ha)
    (mul_le_mul_of_nonneg_left (hw₂.2.2 y hy) hb)

/-- Property 2a (`model.tex:11`): for finite nonempty `X`, `⋃ x ∈ X, responseRegion K X x = K`.
-/
theorem responseRegion_union {d : ℕ} {K X : Set (EuclideanSpace ℝ (Fin d))}
    (hXfin : X.Finite) (hXne : X.Nonempty) : (⋃ x ∈ X, responseRegion K X x) = K := by
  refine Subset.antisymm (iUnion₂_subset fun x _ _ hw ↦ (mem_responseRegion_iff.mp hw).1) ?_
  intro w hw
  obtain ⟨x, hx⟩ := bestResponseSet_nonempty_of_isCompact hXfin.isCompact hXne w
  rw [mem_bestResponseSet_iff] at hx
  exact mem_biUnion hx.1 (mem_responseRegion_iff.mpr ⟨hw, hx⟩)

/-- Property 2b (`model.tex:11`): distinct actions yield response regions with disjoint
interiors. -/
theorem responseRegion_disjoint_interior {d : ℕ} {K X : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    interior (responseRegion K X x) ∩ interior (responseRegion K X y) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro w ⟨hwx, hwy⟩
  have hwin : w ∈ interior (responseRegion K X x ∩ responseRegion K X y) := by
    rw [interior_inter]; exact ⟨hwx, hwy⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hwin
  have hwx_mem := mem_responseRegion_iff.mp (interior_subset hwx)
  have hwy_mem := mem_responseRegion_iff.mp (interior_subset hwy)
  have heq : ⟪x - y, w⟫_ℝ = 0 := by
    rw [inner_sub_left]; linarith [hwx_mem.2.2 y hwy_mem.2.1, hwy_mem.2.2 x hwx_mem.2.1]
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let δ : ℝ := ε / (2 * ‖x - y‖)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let w' : EuclideanSpace ℝ (Fin d) := w - δ • (x - y)
  have hw'_ball : w' ∈ Metric.ball w ε := by
    rw [Metric.mem_ball, dist_eq_norm, show w' - w = -(δ • (x - y)) by dsimp [w']; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hmul : δ * ‖x - y‖ = ε / 2 := by dsimp [δ]; field_simp [hnorm_pos.ne']
    linarith
  have hw'_mem := mem_responseRegion_iff.mp (interior_subset (hball hw'_ball)).1
  have hge : 0 ≤ ⟪x - y, w'⟫_ℝ := by
    rw [inner_sub_left, sub_nonneg]; exact hw'_mem.2.2 y hwy_mem.2.1
  have hlt : ⟪x - y, w'⟫_ℝ < 0 := by
    dsimp [w']
    rw [inner_sub_right, real_inner_smul_right, heq, real_inner_self_eq_norm_sq, zero_sub]
    have : 0 < δ * ‖x - y‖ ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hnorm_pos)
    linarith
  linarith

/-- Property 3 (`model.tex:12`): `responseRegion K X xStar` equals the intersection of `K` with
all optimality halfspaces `{w | 0 ≤ ⟪xStar - x, w⟫_ℝ}` for `x ∈ X`. -/
theorem responseRegion_eq_inter_halfspace {d : ℕ} {K X : Set (EuclideanSpace ℝ (Fin d))}
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) :
    responseRegion K X xStar = K ∩ ⋂ x ∈ X, {w | 0 ≤ ⟪xStar - x, w⟫_ℝ} := by
  ext w
  simp only [mem_responseRegion_iff, hxStar, true_and, mem_inter_iff, mem_iInter, mem_ofPred_eq,
    inner_sub_left, sub_nonneg]

end ContextualRecommendation

/-! ### 5. List contextual recommendation and local contextual recommendation -/
section ListAndLocalContextual

/-- Per-round loss `⟪wStar, xStar⟫_ℝ - sup_{x ∈ L} ⟪wStar, x⟫_ℝ` in list contextual
recommendation (`list-contextual-selection.tex:117`). -/
noncomputable def listRoundLoss {d : ℕ} (wStar xStar : EuclideanSpace ℝ (Fin d))
    (L : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ⟪wStar, xStar⟫_ℝ - sSup ((fun x ↦ ⟪wStar, x⟫_ℝ) '' L)
theorem listRoundLoss_def {d : ℕ} (wStar xStar : EuclideanSpace ℝ (Fin d))
    (L : Set (EuclideanSpace ℝ (Fin d))) :
    listRoundLoss wStar xStar L = ⟪wStar, xStar⟫_ℝ - sSup ((fun x ↦ ⟪wStar, x⟫_ℝ) '' L) := by
  rfl

/-- Per-round list loss is nonnegative when `L ⊆ X` is nonempty and `xStar` is optimal. -/
theorem listRoundLoss_nonneg {d : ℕ} {X L : Set (EuclideanSpace ℝ (Fin d))}
    {wStar xStar : EuclideanSpace ℝ (Fin d)} (hLX : L ⊆ X) (hLne : L.Nonempty)
    (hxStar : xStar ∈ bestResponseSet X wStar) : 0 ≤ listRoundLoss wStar xStar L := by
  rw [listRoundLoss_def, sub_nonneg]
  refine csSup_le (hLne.image _) ?_
  rintro _ ⟨x, hxL, rfl⟩
  dsimp only
  rw [real_inner_comm x wStar, real_inner_comm xStar wStar]
  exact (mem_bestResponseSet_iff.mp hxStar).2 x (hLX hxL)

/-- Total regret `∑ t < T, listRoundLoss wStar (xStar t) (L t)` in list contextual
recommendation. -/
noncomputable def listRecRegret {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (L : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, listRoundLoss wStar (xStar t) (L t)
theorem listRecRegret_def {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (L : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (T : ℕ) :
    listRecRegret wStar xStar L T =
      ∑ t ∈ Finset.range T, listRoundLoss wStar (xStar t) (L t) := by rfl

/-- Validity of local contextual feedback `xLoc`: `xLoc ∈ X` and `⟪x, wStar⟫_ℝ ≤ ⟪xLoc, wStar⟫_ℝ`
for all `x ∈ L`. -/
def IsValidLocalFeedback {d : ℕ} (X L : Set (EuclideanSpace ℝ (Fin d)))
    (wStar xLoc : EuclideanSpace ℝ (Fin d)) : Prop :=
  xLoc ∈ X ∧ ∀ x ∈ L, ⟪x, wStar⟫_ℝ ≤ ⟪xLoc, wStar⟫_ℝ
@[simp, grind =] theorem isValidLocalFeedback_iff {d : ℕ} {X L : Set (EuclideanSpace ℝ (Fin d))}
    {wStar xLoc : EuclideanSpace ℝ (Fin d)} :
    IsValidLocalFeedback X L wStar xLoc ↔
      xLoc ∈ X ∧ ∀ x ∈ L, ⟪x, wStar⟫_ℝ ≤ ⟪xLoc, wStar⟫_ℝ := by rfl

/-- Total regret `∑ t < T, listRoundLoss wStar (xStar t) (L t)` in local contextual
recommendation against the best action offered in `L t`. -/
noncomputable def localRecRegret {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (L : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, listRoundLoss wStar (xStar t) (L t)
theorem localRecRegret_def {d : ℕ} (wStar : EuclideanSpace ℝ (Fin d))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (L : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (T : ℕ) :
    localRecRegret wStar xStar L T =
      ∑ t ∈ Finset.range T, listRoundLoss wStar (xStar t) (L t) := by rfl

/-- Expected regret of a randomized local contextual recommendation sequence over `Ω`. -/
noncomputable def expectedLocalRecRegret {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (wStar : EuclideanSpace ℝ (Fin d)) (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (L : Ω → ℕ → Set (EuclideanSpace ℝ (Fin d))) (T : ℕ) : ℝ :=
  ∫ ω, localRecRegret wStar xStar (L ω) T

theorem expectedLocalRecRegret_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (wStar : EuclideanSpace ℝ (Fin d)) (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (L : Ω → ℕ → Set (EuclideanSpace ℝ (Fin d))) (T : ℕ) :
    expectedLocalRecRegret wStar xStar L T = ∫ ω, localRecRegret wStar xStar (L ω) T := by rfl

end ListAndLocalContextual

end Papers.arxiv_2106_04819

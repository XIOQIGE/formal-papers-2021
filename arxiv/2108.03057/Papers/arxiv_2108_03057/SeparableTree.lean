module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces",
   arXiv:2108.03057, https://arxiv.org/abs/2108.03057, DOI:
   https://doi.org/10.1007/s00013-022-01778-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2108_03057.CantorPartition
public import Papers.arxiv_2108_03057.HaglerStegallTree
public import Papers.arxiv_2108_03057.HobbyRiceBisection
public import Papers.arxiv_2108_03057.QuantitativeInvariants

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Weak*-Compatible Metric and Separable Hagler–Stegall Dyadic Tree

This module formalizes the weak*-compatible metric $\mathrm{d}$ on the dual unit ball $B_{X^*}$
induced by a dense sequence in $B_X$, together with the separable refinement of the Hagler–Stegall
dyadic tree construction (`haglerStegall_tree_separable`) providing Cauchy control along dyadic
branches in Step 5 of Chen, Kania, and Ruan (`arXiv:2108.03057`, Section 3, line 427).

## Main declarations

- `Papers.arxiv_2108_03057.exists_dense_seq_closedBall`: existence of a dense sequence in the
  closed unit ball of a separable normed space.
- `Papers.arxiv_2108_03057.wstarDist`: the weak*-compatible distance
  $\mathrm{d}(x^*, y^*) = \sum_{k=0}^\infty 2^{-(k+1)} \|(x^* - y^*)(d_k)\|$ on `StrongDual ℝ X`.
- `Papers.arxiv_2108_03057.haglerStegall_tree_separable`: refinement of the Hagler–Stegall dyadic
  tree for separable $X$ with weak*-Cauchy control along branches.

## Source correspondence

- `main.tex` (Section 3, line 427): weak*-compatible metric on
  $B_{X^*}$ for separable $X$ and dyadic tree $(f_{n,i}, x_{n,i})$ with shrinking diameters.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2108_03057

/-- Local normed group instance on `L1UnitInterval`. -/
noncomputable local instance instNormedAddCommGroupL1SepTree :
    NormedAddCommGroup L1UnitInterval :=
  MeasureTheory.Lp.instNormedAddCommGroup

/-- Local normed space instance on `L1UnitInterval`. -/
noncomputable local instance instNormedSpaceL1SepTree :
    NormedSpace ℝ L1UnitInterval :=
  MeasureTheory.Lp.instNormedSpace

/-- Local normed group instance on `StrongDual ℝ Y`. -/
noncomputable local instance instNormedAddCommGroupStrongDualSepTree
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (StrongDual ℝ Y) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Y) (F := ℝ)

/-- Local normed space instance on `StrongDual ℝ Y`. -/
noncomputable local instance instNormedSpaceStrongDualSepTree
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (StrongDual ℝ Y) :=
  ContinuousLinearMap.toNormedSpace

/-! ### 1. Weak*-compatible metric on the dual unit ball $B_{X^*}$ for separable $X$ -/

section WeakStarMetric

/-- Every separable normed space admits a sequence in its closed unit ball that is dense in
`closedBall (0 : X) 1`. -/
theorem exists_dense_seq_closedBall (X : Type*) [NormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] :
    ∃ d : ℕ → X, (∀ k : ℕ, ‖d k‖ ≤ 1) ∧
      ∀ x ∈ closedBall (0 : X) 1, ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ‖x - d k‖ < δ := by
  have hsc : SecondCountableTopology X :=
    UniformSpace.secondCountable_of_separable X
  have hsub_sep : TopologicalSpace.SeparableSpace (closedBall (0 : X) 1) :=
    inferInstance
  have hne : Nonempty (closedBall (0 : X) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨d₀, hd₀⟩ := TopologicalSpace.exists_dense_seq (closedBall (0 : X) 1)
  refine ⟨fun k ↦ (d₀ k).1, fun k ↦ ?_, fun x hx δ hδ ↦ ?_⟩
  · have hk := (d₀ k).2
    rw [mem_closedBall, dist_zero_right] at hk
    exact hk
  · have hmem : (⟨x, hx⟩ : closedBall (0 : X) 1) ∈ closure (Set.range d₀) :=
      hd₀.closure_range ▸ mem_univ _
    obtain ⟨_, ⟨k, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
    exact ⟨k, by simpa [Subtype.dist_eq, dist_eq_norm] using hdist⟩

/-- The weak*-compatible distance
$\mathrm{d}(x^*, y^*) = \sum_{k=0}^\infty 2^{-(k+1)} \|(x^* - y^*)(d_k)\|$
on `StrongDual ℝ X` associated with a sequence `d : ℕ → X`. -/
noncomputable def wstarDist {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (xStar yStar : StrongDual ℝ X) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ‖(xStar - yStar) (d k)‖

private lemma wstarDist_term_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (xStar yStar : StrongDual ℝ X) (k : ℕ) :
    0 ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖(xStar - yStar) (d k)‖ :=
  by positivity

/-- Summability of the series defining `wstarDist` when `‖d k‖ ≤ 1`. -/
lemma wstarDist_summable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1) (xStar yStar : StrongDual ℝ X) :
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * ‖(xStar - yStar) (d k)‖) := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * ‖xStar - yStar‖) :=
    (((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 2 : ℝ)).congr fun k ↦ by rw [pow_succ']).mul_right _
  refine Summable.of_nonneg_of_le (wstarDist_term_nonneg d xStar yStar) (fun k ↦ ?_) hgeom
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖(xStar - yStar) (d k)‖ ≤ ‖xStar - yStar‖ * ‖d k‖ := (xStar - yStar).le_opNorm (d k)
    _ ≤ ‖xStar - yStar‖ * 1 :=
        mul_le_mul_of_nonneg_left (hd_norm k) (norm_nonneg _)
    _ = ‖xStar - yStar‖ := mul_one _

/-- Nonnegativity of `wstarDist`. -/
lemma wstarDist_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (xStar yStar : StrongDual ℝ X) :
    0 ≤ wstarDist d xStar yStar :=
  tsum_nonneg (wstarDist_term_nonneg d xStar yStar)

/-- Self-distance under `wstarDist` is zero. -/
lemma wstarDist_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (xStar : StrongDual ℝ X) :
    wstarDist d xStar xStar = 0 := by
  simp [wstarDist]

/-- Symmetry of `wstarDist`. -/
lemma wstarDist_comm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (xStar yStar : StrongDual ℝ X) :
    wstarDist d xStar yStar = wstarDist d yStar xStar := by
  unfold wstarDist
  exact tsum_congr fun k ↦ by simp only [sub_apply, norm_sub_rev]

/-- Triangle inequality for `wstarDist`. -/
lemma wstarDist_triangle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1) (xStar yStar zStar : StrongDual ℝ X) :
    wstarDist d xStar zStar ≤ wstarDist d xStar yStar + wstarDist d yStar zStar := by
  have hs1 := wstarDist_summable hd_norm xStar yStar
  have hs2 := wstarDist_summable hd_norm yStar zStar
  have hs3 := wstarDist_summable hd_norm xStar zStar
  rw [wstarDist, wstarDist, wstarDist, ← hs1.tsum_add hs2]
  refine hs3.tsum_le_tsum (fun k ↦ ?_) (hs1.add hs2)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : (xStar - zStar) (d k) = (xStar - yStar) (d k) + (yStar - zStar) (d k) := by
    simp only [sub_apply]
    abel
  rw [hsub]
  exact norm_add_le _ _

/-- Definiteness of `wstarDist` on `closedBall (0 : StrongDual ℝ X) 1` when `d` is dense in
`closedBall (0 : X) 1`. -/
lemma eq_of_wstarDist_eq_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1)
    (hd_dense : ∀ x ∈ closedBall (0 : X) 1, ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ‖x - d k‖ < δ)
    {xStar yStar : StrongDual ℝ X}
    (hx : xStar ∈ closedBall (0 : StrongDual ℝ X) 1)
    (hy : yStar ∈ closedBall (0 : StrongDual ℝ X) 1)
    (h0 : wstarDist d xStar yStar = 0) :
    xStar = yStar := by
  have hall : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ‖(xStar - yStar) (d k)‖ = 0 := by
    intro k
    by_contra hne
    have hpos : 0 < (1 / 2 : ℝ) ^ (k + 1) * ‖(xStar - yStar) (d k)‖ :=
      lt_of_le_of_ne (wstarDist_term_nonneg d xStar yStar k) (Ne.symm hne)
    have hsum_pos := (wstarDist_summable hd_norm xStar yStar).tsum_pos
      (wstarDist_term_nonneg d xStar yStar) k hpos
    linarith [show ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) * ‖(xStar - yStar) (d m)‖ = 0 from h0]
  have hdk : ∀ k : ℕ, (xStar - yStar) (d k) = 0 := fun k ↦ by
    have h1 := mul_eq_zero.mp (hall k)
    rcases h1 with hpow | hnorm
    · exact False.elim (pow_ne_zero _ (by norm_num) hpow)
    · exact norm_eq_zero.mp hnorm
  have hx_norm : ‖xStar‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
  have hy_norm : ‖yStar‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
  have hdiff_norm : ‖xStar - yStar‖ ≤ 2 := by
    calc ‖xStar - yStar‖ ≤ ‖xStar‖ + ‖yStar‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hx_norm hy_norm
      _ = 2 := by norm_num
  have hball_eq : ∀ z ∈ closedBall (0 : X) 1, (xStar - yStar) z = 0 := by
    intro z hz
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := hd_dense z hz (ε / 3) (by linarith)
    have hsub : (xStar - yStar) z = (xStar - yStar) (z - d k) := by
      rw [map_sub, hdk k, sub_zero]
    rw [hsub, zero_add]
    calc ‖(xStar - yStar) (z - d k)‖ ≤ ‖xStar - yStar‖ * ‖z - d k‖ :=
          (xStar - yStar).le_opNorm _
      _ ≤ 2 * (ε / 3) := mul_le_mul hdiff_norm hk.le (norm_nonneg _) zero_le_two
      _ ≤ ε := by linarith
  ext x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hz : ‖x‖⁻¹ • x ∈ closedBall (0 : X) 1 := by
      simp [mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    have h1 := hball_eq (‖x‖⁻¹ • x) hz
    rw [map_smul, smul_eq_mul, mul_eq_zero] at h1
    rcases h1 with hinv | hsub
    · exact False.elim (inv_ne_zero hx_pos.ne' hinv)
    · exact sub_eq_zero.mp hsub

private lemma wstarDist_tail_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1)
    {xStar yStar : StrongDual ℝ X}
    (hx : xStar ∈ closedBall (0 : StrongDual ℝ X) 1)
    (hy : yStar ∈ closedBall (0 : StrongDual ℝ X) 1)
    {N : ℕ} (hagree : ∀ k < N, xStar (d k) = yStar (d k)) :
    wstarDist d xStar yStar ≤ (1 / 2 : ℝ) ^ N * 2 := by
  have hx_norm : ‖xStar‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
  have hy_norm : ‖yStar‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
  have hdiff_norm : ‖xStar - yStar‖ ≤ 2 := by
    calc ‖xStar - yStar‖ ≤ ‖xStar‖ + ‖yStar‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hx_norm hy_norm
      _ = 2 := by norm_num
  have hsum := wstarDist_summable hd_norm xStar yStar
  rw [wstarDist, ← hsum.sum_add_tsum_nat_add N]
  have hhead : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * ‖(xStar - yStar) (d k)‖ = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    simp [hagree k hk_lt]
  rw [hhead, zero_add]
  have hmaj : Summable (fun s : ℕ ↦ (1 / 2 : ℝ) ^ N * ((1 / 2 : ℝ) ^ s)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' s : ℕ, (1 / 2 : ℝ) ^ (s + N + 1) * ‖(xStar - yStar) (d (s + N))‖
      ≤ ∑' s : ℕ, (1 / 2 : ℝ) ^ N * ((1 / 2 : ℝ) ^ s) := by
        refine (hsum.comp_injective (add_left_injective N)).tsum_le_tsum (fun s ↦ ?_) hmaj
        have hpow : (1 / 2 : ℝ) ^ (s + N + 1) * 2 = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ s := by
          have : s + N + 1 = N + (s + 1) := by omega
          rw [this, pow_add, pow_succ']
          ring
        have hterm : ‖(xStar - yStar) (d (s + N))‖ ≤ 2 := by
          calc ‖(xStar - yStar) (d (s + N))‖ ≤ ‖xStar - yStar‖ * ‖d (s + N)‖ :=
                (xStar - yStar).le_opNorm _
            _ ≤ 2 * 1 := mul_le_mul hdiff_norm (hd_norm _) (norm_nonneg _) zero_le_two
            _ = 2 := mul_one 2
        calc (1 / 2 : ℝ) ^ (s + N + 1) * ‖(xStar - yStar) (d (s + N))‖
            ≤ (1 / 2 : ℝ) ^ (s + N + 1) * 2 :=
              mul_le_mul_of_nonneg_left hterm (by positivity)
          _ = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ s := hpow
    _ = (1 / 2 : ℝ) ^ N * ∑' s : ℕ, (1 / 2 : ℝ) ^ s := tsum_mul_left
    _ = (1 / 2 : ℝ) ^ N * 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

/-- Weak*-continuity of `φ ↦ wstarDist d φ yStar` on the weak* closed unit ball. -/
lemma continuous_wstarDist_weakDual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1)
    {yStar : StrongDual ℝ X} (hy : yStar ∈ closedBall (0 : StrongDual ℝ X) 1) :
    Continuous (fun φ : WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ X) 1 ↦
      wstarDist d (WeakDual.toStrongDual φ.1) yStar) := by
  let BWeak := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ X) 1
  let f : ℕ → BWeak → ℝ := fun k φ ↦
    (1 / 2 : ℝ) ^ (k + 1) * ‖(WeakDual.toStrongDual φ.1 - yStar) (d k)‖
  have hy_norm : ‖yStar‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
  have hf_cont : ∀ k : ℕ, Continuous (f k) := fun k ↦ by
    refine continuous_const.mul (Continuous.norm ?_)
    have heval : Continuous (fun φ : BWeak ↦ φ.1 (d k)) :=
      (WeakDual.eval_continuous (d k)).comp continuous_subtype_val
    exact heval.sub continuous_const
  have hf_bound : ∀ (k : ℕ) (φ : BWeak), ‖f k φ‖ ≤ (1 / 2 : ℝ) ^ k := fun k φ ↦ by
    have hφ_norm : ‖WeakDual.toStrongDual φ.1‖ ≤ 1 := by
      have hmem := φ.2
      rw [mem_preimage, mem_closedBall, dist_zero_right] at hmem
      exact hmem
    have hdiff_norm : ‖WeakDual.toStrongDual φ.1 - yStar‖ ≤ 2 := by
      calc ‖WeakDual.toStrongDual φ.1 - yStar‖ ≤ ‖WeakDual.toStrongDual φ.1‖ + ‖yStar‖ :=
            norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hφ_norm hy_norm
        _ = 2 := by norm_num
    dsimp [f]
    rw [abs_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) ^ (k + 1) * ‖(WeakDual.toStrongDual φ.1 - yStar) (d k)‖
        ≤ (1 / 2 : ℝ) ^ (k + 1) * (2 * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ‖(WeakDual.toStrongDual φ.1 - yStar) (d k)‖
              ≤ ‖WeakDual.toStrongDual φ.1 - yStar‖ * ‖d k‖ :=
                (WeakDual.toStrongDual φ.1 - yStar).le_opNorm _
            _ ≤ 2 * 1 := mul_le_mul hdiff_norm (hd_norm k) (norm_nonneg _) zero_le_two
      _ = (1 / 2 : ℝ) ^ k := by rw [pow_succ']; ring
  exact continuous_tsum hf_cont (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hf_bound

end WeakStarMetric

/-! ### 2. Separable Hagler–Stegall dyadic tree with weak*-Cauchy control -/

section SeparableHaglerStegallTree

private def baseLevelSep {α : ℕ → Type*} (x0 : α 0) : ∀ {m}, m ≤ 0 → α m := fun hm ↦
  (Nat.le_zero.mp hm).symm ▸ x0

private def extendLevelSep {α : ℕ → Type*} {N : ℕ} (prev : ∀ m ≤ N, α m) (next : α (N + 1)) :
    ∀ m ≤ N + 1, α m := fun m hm ↦
  if h : m ≤ N then prev m h else (by omega : m = N + 1) ▸ next

private lemma extendLevelSep_of_le {α : ℕ → Type*} {N : ℕ} (prev : ∀ m ≤ N, α m)
    (next : α (N + 1)) {m : ℕ} (hm : m ≤ N) :
    extendLevelSep prev next m (Nat.le_succ_of_le hm) = prev m hm := by
  dsimp [extendLevelSep]; split_ifs; rfl

private lemma extendLevelSep_top {α : ℕ → Type*} {N : ℕ} (prev : ∀ m ≤ N, α m)
    (next : α (N + 1)) :
    extendLevelSep prev next (N + 1) le_rfl = next := by
  dsimp [extendLevelSep]; split_ifs with h
  · omega
  · rfl

private noncomputable def dyadicStepFunSep (n : ℕ) (S : Set ℝ) : ℝ → ℝ :=
  S.indicator fun _ ↦ (2 : ℝ) ^ n

private lemma dyadicStepFunSep_memLp (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    MemLp (dyadicStepFunSep n S) 1 unitIntervalMeasure :=
  memLp_indicator_const' hS ((2 : ℝ) ^ n)

private noncomputable def dyadicStepLpSep (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    L1UnitInterval :=
  (dyadicStepFunSep_memLp n hS).toLp (dyadicStepFunSep n S)

private lemma dyadicStepLpSep_congr (n : ℕ) {S T : Set ℝ} (hST : S = T) (hS : MeasurableSet S)
    (hT : MeasurableSet T) : dyadicStepLpSep n hS = dyadicStepLpSep n hT := by
  subst hST; rfl

private lemma dyadicStepLpSep_norm_one (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    (hval : unitIntervalMeasure S = (2⁻¹ : ℝ≥0∞) ^ n) : ‖dyadicStepLpSep n hS‖ = 1 := by
  rw [dyadicStepLpSep, Lp.norm_def, eLpNorm_congr_ae (dyadicStepFunSep_memLp n hS).coeFn_toLp,
    eLpNorm_one_eq_lintegral_eNorm (dyadicStepFunSep_memLp n hS).aestronglyMeasurable]
  have hfun : (fun t ↦ ‖dyadicStepFunSep n S t‖ₑ) =
      S.indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ n)) := by
    ext t; by_cases ht : t ∈ S <;> simp [dyadicStepFunSep, ht, Real.eNorm_eq_ofReal_abs]
  rw [hfun, lintegral_indicator_const hS, hval,
    ENNReal.ofReal_pow (zero_le_two : (0 : ℝ) ≤ 2) n, ENNReal.ofReal_ofNat, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, ENNReal.toReal_one]

private structure PartialTreeSep {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : L1UnitInterval →L[ℝ] StrongDual ℝ X) (c : ℝ) (ε : ℕ → ℝ) (d : ℕ → X) (N : ℕ) where
  E : ∀ m ≤ N, Fin (2 ^ m) → Set ℝ
  hE_meas : ∀ m (hm : m ≤ N) i, MeasurableSet (E m hm i)
  hE_sub : ∀ m (hm : m ≤ N) i, E m hm i ⊆ unitInterval
  hE_disj : ∀ m (hm : m ≤ N), Pairwise (Disjoint on E m hm)
  hE_val : ∀ m (hm : m ≤ N) i, unitIntervalMeasure (E m hm i) = (2⁻¹ : ℝ≥0∞) ^ m
  hE_split : ∀ m (hm : m + 1 ≤ N) (i : Fin (2 ^ m)),
    E (m + 1) hm ⟨2 * i.1, by rw [pow_succ']; omega⟩ ∪
      E (m + 1) hm ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ = E m (Nat.le_of_succ_le hm) i
  x : ∀ m ≤ N, Fin (2 ^ m) → X
  hx_eval_le : ∀ n (hn : n ≤ N) (i : Fin (2 ^ n)) m (hm : m ≤ n) (j : Fin (2 ^ m)),
    A (dyadicStepLpSep n (hE_meas n hn i)) (x m (hm.trans hn) j) =
      if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1 else 0
  hd_agree : ∀ n (hn : n ≤ N) (i : Fin (2 ^ n)) m (hm : m ≤ n) (j : Fin (2 ^ m)),
    TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ → ∀ r < m + 4,
      A (dyadicStepLpSep n (hE_meas n hn i)) (d r) =
        A (dyadicStepLpSep m (hE_meas m (hm.trans hn) j)) (d r)
  hx_sup_le : ∀ n (hn : n ≤ N) (t : Fin (2 ^ n) → ℝ),
    ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ) ≤ ‖∑ i : Fin (2 ^ n), t i • x n hn i‖
  hx_le_sup : ∀ n (hn : n ≤ N) (t : Fin (2 ^ n) → ℝ),
    ‖∑ i : Fin (2 ^ n), t i • x n hn i‖ ≤
      c * (1 + ε n) * ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ)

private lemma treeIndex_le_same_level_sep {n : ℕ} {i j : Fin (2 ^ n)} :
    TreeIndex.le ⟨n, i⟩ ⟨n, j⟩ ↔ i = j := by
  simp [TreeIndex.le_iff_eq_of_n_eq (a := ⟨n, i⟩) (b := ⟨n, j⟩) rfl]

private lemma treeIndex_le_succ_left_sep {m n : ℕ} (hmn : m ≤ n) (i : Fin (2 ^ (n + 1)))
    (j : Fin (2 ^ m)) : TreeIndex.le ⟨n + 1, i⟩ ⟨m, j⟩ ↔
      TreeIndex.le ⟨n, ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by
        rw [← pow_succ']; exact i.2)⟩⟩ ⟨m, j⟩ := by
  simp only [TreeIndex.le_def]
  have hsub : n + 1 - m = (n - m) + 1 := by omega
  set D : ℕ := 2 ^ (n - m)
  have hpow1 : 2 ^ (n + 1 - m) * j.1 = 2 * (D * j.1) := by rw [hsub, pow_succ]; ring
  have hpow2 : 2 ^ (n + 1 - m) * (j.1 + 1) = 2 * (D * (j.1 + 1)) := by rw [hsub, pow_succ]; ring
  have hpos : 1 ≤ D * (j.1 + 1) := Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
  rw [hpow1, hpow2]
  refine ⟨fun ⟨_, hlo, hhi⟩ ↦ ⟨hmn, by omega, by omega⟩,
    fun ⟨_, hlo, hhi⟩ ↦ ⟨by omega, by omega, by omega⟩⟩

private noncomputable def buildPartialTreeSep {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : L1UnitInterval →L[ℝ] StrongDual ℝ X)
    (B : StrongDual ℝ X →L[ℝ] L1UnitInterval)
    (hBA : B.comp A = ContinuousLinearMap.id ℝ L1UnitInterval)
    (hA_norm : ‖A‖ = 1) {c : ℝ} (hB_norm : ‖B‖ < c)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (d : ℕ → X) (N : ℕ) :
    PartialTreeSep A c ε d N :=
  Nat.rec (motive := PartialTreeSep A c ε d)
    (by
      let E0 : Fin (2 ^ 0) → Set ℝ := fun _ ↦ unitInterval
      have hE0_meas : ∀ i, MeasurableSet (E0 i) := fun _ ↦ measurableSet_Icc
      have hE0_sub : ∀ i, E0 i ⊆ unitInterval := fun _ ↦ Subset.rfl
      have hE0_disj : Pairwise (Disjoint on E0) := fun i j hij ↦
        False.elim (hij (Fin.ext (by have := i.2; have := j.2; omega)))
      have hE0_val : ∀ i, unitIntervalMeasure (E0 i) = (2⁻¹ : ℝ≥0∞) ^ 0 := fun _ ↦ by
        dsimp [E0]; rw [pow_zero, unitIntervalMeasure_def, Measure.restrict_apply_self,
          show (unitInterval : Set ℝ) = Icc 0 1 from rfl, Real.volume_Icc]; norm_num
      let hblk := exists_biorthogonal_linfty_block A B hBA hA_norm hB_norm (hε 0) 0 E0
        hE0_meas hE0_disj hE0_val
      let x0 : Fin (2 ^ 0) → X := Classical.choose hblk
      have hx0 := Classical.choose_spec hblk
      exact {
        E := @baseLevelSep (fun m ↦ Fin (2 ^ m) → Set ℝ) E0
        hE_meas := fun m hm ↦ by obtain rfl := Nat.le_zero.mp hm; exact hE0_meas
        hE_sub := fun m hm ↦ by obtain rfl := Nat.le_zero.mp hm; exact hE0_sub
        hE_disj := fun m hm ↦ by obtain rfl := Nat.le_zero.mp hm; exact hE0_disj
        hE_val := fun m hm ↦ by obtain rfl := Nat.le_zero.mp hm; exact hE0_val
        hE_split := fun _ hm _ ↦ by dsimp at hm; omega
        x := @baseLevelSep (fun m ↦ Fin (2 ^ m) → X) x0
        hx_eval_le := fun n hn i m hm j ↦ by
          obtain rfl := Nat.le_zero.mp hn; obtain rfl := Nat.le_zero.mp hm
          have hij : i = j := Fin.ext (by have := i.2; have := j.2; omega)
          subst hij
          have heq0 : dyadicStepLpSep 0 (hE0_meas i) =
              (memLp_indicator_const' (hE0_meas i) 1).toLp ((E0 i).indicator 1) := by
            ext1; refine EventuallyEq.trans (MemLp.coeFn_toLp _)
              (EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm)
            exact Eventually.of_forall fun t ↦ by
              dsimp [dyadicStepFunSep]; by_cases ht : t ∈ E0 i <;> simp [ht]
          simpa [baseLevelSep, TreeIndex.le_refl, heq0] using hx0.1 i i
        hd_agree := fun n hn i m hm j _ _ _ ↦ by
          obtain rfl := Nat.le_zero.mp hn; obtain rfl := Nat.le_zero.mp hm
          have hij : i = j := Fin.ext (by have := i.2; have := j.2; omega)
          subst hij; rfl
        hx_sup_le := fun n hn t ↦ by obtain rfl := Nat.le_zero.mp hn; exact (hx0.2 t).1
        hx_le_sup := fun n hn t ↦ by obtain rfl := Nat.le_zero.mp hn; exact (hx0.2 t).2 })
    (fun N prev ↦ by
      let Idx := (Σ m : Fin (N + 1), Fin (2 ^ m.1)) ⊕ Fin (N + 4)
      let k : ℕ := Fintype.card Idx
      let eIdx : Idx ≃ Fin k := Fintype.equivFin Idx
      let vecOfIdx : Idx → X := fun p ↦ match p with
        | Sum.inl q => prev.x q.1.1 (Nat.le_of_lt_succ q.1.2) q.2
        | Sum.inr r => d r.1
      let Λ_idx : Idx → (L1UnitInterval →L[ℝ] ℝ) := fun p ↦
        (ContinuousLinearMap.apply ℝ ℝ (vecOfIdx p)).comp A
      let ψ : Fin k → ℝ → ℝ := fun r ↦
        Classical.choose (exists_radonNikodym_density (Λ_idx (eIdx.symm r)))
      have hψ : ∀ r : Fin k, Integrable (ψ r) unitIntervalMeasure ∧
          ∀ {S : Set ℝ} (hS : MeasurableSet S) (a : ℝ),
            Λ_idx (eIdx.symm r) ((memLp_indicator_const' hS a).toLp (S.indicator fun _ ↦ a)) =
              a * ∫ t in S, ψ r t ∂unitIntervalMeasure := fun r ↦
        Classical.choose_spec (exists_radonNikodym_density (Λ_idx (eIdx.symm r)))
      let bisect (i : Fin (2 ^ N)) := hobbyRice_bisection ψ (fun r ↦ (hψ r).1)
        (prev.hE_meas N le_rfl i) (prev.hE_sub N le_rfl i)
      let E₀ : Fin (2 ^ N) → Set ℝ := fun i ↦ Classical.choose (bisect i)
      let E₁ : Fin (2 ^ N) → Set ℝ := fun i ↦ Classical.choose (Classical.choose_spec (bisect i))
      have hbisect : ∀ i : Fin (2 ^ N), MeasurableSet (E₀ i) ∧ MeasurableSet (E₁ i) ∧
          E₀ i ⊆ prev.E N le_rfl i ∧ E₁ i ⊆ prev.E N le_rfl i ∧ Disjoint (E₀ i) (E₁ i) ∧
          E₀ i ∪ E₁ i = prev.E N le_rfl i ∧
          unitIntervalMeasure (E₀ i) = (1 / 2 : ℝ≥0∞) * unitIntervalMeasure (prev.E N le_rfl i) ∧
          unitIntervalMeasure (E₁ i) = (1 / 2 : ℝ≥0∞) * unitIntervalMeasure (prev.E N le_rfl i) ∧
          ∀ r : Fin k, ∫ t in E₀ i, ψ r t ∂unitIntervalMeasure =
            ∫ t in E₁ i, ψ r t ∂unitIntervalMeasure := fun i ↦
        Classical.choose_spec (Classical.choose_spec (bisect i))
      let parentOf (l : Fin (2 ^ (N + 1))) : Fin (2 ^ N) :=
        ⟨l.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact l.2)⟩
      let ENext : Fin (2 ^ (N + 1)) → Set ℝ := fun l ↦
        if l.1 % 2 = 0 then E₀ (parentOf l) else E₁ (parentOf l)
      have hENext_meas : ∀ l, MeasurableSet (ENext l) := fun l ↦ by
        dsimp [ENext]; split_ifs; exacts [(hbisect _).1, (hbisect _).2.1]
      have hENext_sub : ∀ l, ENext l ⊆ unitInterval := fun l ↦ by
        dsimp [ENext]; split_ifs
        exacts [(hbisect _).2.2.1.trans (prev.hE_sub N le_rfl _),
          (hbisect _).2.2.2.1.trans (prev.hE_sub N le_rfl _)]
      have hENext_disj : Pairwise (Disjoint on ENext) := by
        intro l₁ l₂ hne
        change Disjoint (if l₁.1 % 2 = 0 then E₀ (parentOf l₁) else E₁ (parentOf l₁))
          (if l₂.1 % 2 = 0 then E₀ (parentOf l₂) else E₁ (parentOf l₂))
        by_cases hp : parentOf l₁ = parentOf l₂
        · have hp_val : l₁.1 / 2 = l₂.1 / 2 := congrArg Fin.val hp
          have hmod_ne : (l₁.1 % 2 = 0) ↔ ¬ (l₂.1 % 2 = 0) := by
            have : l₁.1 ≠ l₂.1 := Fin.val_ne_of_ne hne; omega
          by_cases h1 : l₁.1 % 2 = 0 <;> by_cases h2 : l₂.1 % 2 = 0
          · exfalso; exact (hmod_ne.mp h1) h2
          · simp only [hp, h1, h2, ↓reduceIte]; exact (hbisect _).2.2.2.2.1
          · simp only [hp, h1, h2, ↓reduceIte]; exact (hbisect _).2.2.2.2.1.symm
          · exfalso; have := mt hmod_ne.mpr h1; push Not at this; exact h2 this
        · refine (prev.hE_disj N le_rfl hp).mono ?_ ?_ <;>
            (split_ifs; exacts [(hbisect _).2.2.1, (hbisect _).2.2.2.1])
      have hENext_val : ∀ l, unitIntervalMeasure (ENext l) = (2⁻¹ : ℝ≥0∞) ^ (N + 1) := fun l ↦ by
        dsimp [ENext]; split_ifs
        · rw [(hbisect _).2.2.2.2.2.2.1, prev.hE_val N le_rfl _, one_div, pow_succ']
        · rw [(hbisect _).2.2.2.2.2.2.2.1, prev.hE_val N le_rfl _, one_div, pow_succ']
      let hblk := exists_biorthogonal_linfty_block A B hBA hA_norm hB_norm (hε (N + 1)) (N + 1)
        ENext hENext_meas hENext_disj hENext_val
      let xNext : Fin (2 ^ (N + 1)) → X := Classical.choose hblk
      have hxNext := Classical.choose_spec hblk
      have hENext_split : ∀ i : Fin (2 ^ N), ENext ⟨2 * i.1, by rw [pow_succ']; omega⟩ ∪
          ENext ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ = prev.E N le_rfl i := fun i ↦ by
        have hp0 : parentOf ⟨2 * i.1, by rw [pow_succ']; omega⟩ = i :=
          Fin.ext (by dsimp [parentOf]; omega)
        have hp1 : parentOf ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ = i :=
          Fin.ext (by dsimp [parentOf]; omega)
        dsimp [ENext]; rw [hp0, hp1]; split_ifs <;> first | omega | exact (hbisect i).2.2.2.2.2.1
      have hA_bisect_idx : ∀ (p : Idx) (l : Fin (2 ^ (N + 1))),
          A (dyadicStepLpSep (N + 1) (hENext_meas l)) (vecOfIdx p) =
            A (dyadicStepLpSep N (prev.hE_meas N le_rfl (parentOf l))) (vecOfIdx p) := by
        intro p l; let r : Fin k := eIdx p
        have hΛ_apply : ∀ (n' : ℕ) {S : Set ℝ} (hS : MeasurableSet S),
            A (dyadicStepLpSep n' hS) (vecOfIdx p) =
              (2 : ℝ) ^ n' * ∫ t in S, ψ r t ∂unitIntervalMeasure := fun n' S hS ↦ by
          have h1 := (hψ r).2 hS ((2 : ℝ) ^ n'); rwa [eIdx.symm_apply_apply p] at h1
        rw [hΛ_apply (N + 1) (hENext_meas l), hΛ_apply N (prev.hE_meas N le_rfl (parentOf l))]
        have hint_sum : (∫ t in E₀ (parentOf l), ψ r t ∂unitIntervalMeasure) +
            (∫ t in E₁ (parentOf l), ψ r t ∂unitIntervalMeasure) =
            ∫ t in prev.E N le_rfl (parentOf l), ψ r t ∂unitIntervalMeasure := by
          rw [← setIntegral_union (hbisect (parentOf l)).2.2.2.2.1 (hbisect (parentOf l)).2.1
            ((hψ r).1.integrableOn) ((hψ r).1.integrableOn), (hbisect (parentOf l)).2.2.2.2.2.1]
        have hint_eq := (hbisect (parentOf l)).2.2.2.2.2.2.2.2 r
        have hint_half : (∫ t in ENext l, ψ r t ∂unitIntervalMeasure) =
            (1 / 2 : ℝ) * ∫ t in prev.E N le_rfl (parentOf l), ψ r t ∂unitIntervalMeasure := by
          dsimp [ENext]; split_ifs <;> linarith
        rw [hint_half, pow_succ']; ring
      have hExtE : ∀ {P : ∀ m, (Fin (2 ^ m) → Set ℝ) → Prop},
          (∀ m (hm : m ≤ N), P m (prev.E m hm)) → P (N + 1) ENext →
          ∀ m (hm : m ≤ N + 1), P m (extendLevelSep prev.E ENext m hm) := fun hP0 hP1 m hm ↦ by
        by_cases h : m ≤ N
        · rw [extendLevelSep_of_le prev.E ENext h]; exact hP0 m h
        · obtain rfl : m = N + 1 := by omega
          rw [extendLevelSep_top]; exact hP1
      have hExtX : ∀ {P : ∀ m, (Fin (2 ^ m) → X) → Prop},
          (∀ m (hm : m ≤ N), P m (prev.x m hm)) → P (N + 1) xNext →
          ∀ m (hm : m ≤ N + 1), P m (extendLevelSep prev.x xNext m hm) := fun hP0 hP1 m hm ↦ by
        by_cases h : m ≤ N
        · rw [extendLevelSep_of_le prev.x xNext h]; exact hP0 m h
        · obtain rfl : m = N + 1 := by omega
          rw [extendLevelSep_top]; exact hP1
      exact {
        E := extendLevelSep prev.E ENext
        hE_meas := hExtE (P := fun m E' ↦ ∀ i : Fin (2 ^ m), MeasurableSet (E' i))
          prev.hE_meas hENext_meas
        hE_sub := hExtE (P := fun m E' ↦ ∀ i : Fin (2 ^ m), E' i ⊆ unitInterval)
          prev.hE_sub hENext_sub
        hE_disj := hExtE (P := fun _ E' ↦ Pairwise (Disjoint on E')) prev.hE_disj hENext_disj
        hE_val := hExtE (P := fun m E' ↦ ∀ i : Fin (2 ^ m),
            unitIntervalMeasure (E' i) = (2⁻¹ : ℝ≥0∞) ^ m) prev.hE_val hENext_val
        hE_split := fun m hm i ↦ by
          by_cases h : m + 1 ≤ N
          · rw [extendLevelSep_of_le prev.E ENext h, extendLevelSep_of_le prev.E ENext (by omega)]
            exact prev.hE_split m h i
          · obtain rfl : m = N := by omega
            rw [extendLevelSep_top, extendLevelSep_of_le prev.E ENext (le_refl _)]
            exact hENext_split i
        x := extendLevelSep prev.x xNext
        hx_eval_le := fun n hn i m hm j ↦ by
          by_cases hn_le : n ≤ N
          · rw [dyadicStepLpSep_congr n (congrFun (extendLevelSep_of_le prev.E ENext hn_le) i)
                _ (prev.hE_meas n hn_le i), extendLevelSep_of_le prev.x xNext (hm.trans hn_le)]
            exact prev.hx_eval_le n hn_le i m hm j
          · obtain rfl : n = N + 1 := by omega
            rw [dyadicStepLpSep_congr (N + 1) (congrFun (extendLevelSep_top prev.E ENext) i)
              _ (hENext_meas i)]
            by_cases hm_le : m ≤ N
            · rw [extendLevelSep_of_le prev.x xNext hm_le]
              have hbis := hA_bisect_idx (Sum.inl ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, j⟩) i
              dsimp [vecOfIdx] at hbis
              rw [hbis, prev.hx_eval_le N le_rfl _ m hm_le j]
              simp only [treeIndex_le_succ_left_sep hm_le i j]; rfl
            · obtain rfl : m = N + 1 := by omega
              rw [extendLevelSep_top]; simp only [treeIndex_le_same_level_sep]
              have heqN : dyadicStepLpSep (N + 1) (hENext_meas i) =
                  (((show (2 : ℝ) ^ (N + 1) • (ENext i).indicator 1 =
                        (ENext i).indicator fun _ ↦ (2 : ℝ) ^ (N + 1) by
                      ext t; rw [Pi.smul_apply, smul_eq_mul]
                      by_cases ht : t ∈ ENext i <;> simp [ht]) ▸
                    memLp_indicator_const' (hENext_meas i) ((2 : ℝ) ^ (N + 1))) :
                      MemLp ((2 : ℝ) ^ (N + 1) • (ENext i).indicator 1) 1 unitIntervalMeasure).toLp
                    ((2 : ℝ) ^ (N + 1) • (ENext i).indicator 1) := by
                ext1; refine EventuallyEq.trans (MemLp.coeFn_toLp _)
                  (EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm)
                exact Eventually.of_forall fun t ↦ by
                  dsimp [dyadicStepFunSep]; by_cases ht : t ∈ ENext i <;> simp [ht]
              rw [heqN]; exact hxNext.1 i j
        hd_agree := fun n hn i m hm j hle r hr ↦ by
          by_cases hn_le : n ≤ N
          · rw [dyadicStepLpSep_congr n (congrFun (extendLevelSep_of_le prev.E ENext hn_le) i)
                _ (prev.hE_meas n hn_le i),
              dyadicStepLpSep_congr m
                (congrFun (extendLevelSep_of_le prev.E ENext (hm.trans hn_le)) j)
                _ (prev.hE_meas m (hm.trans hn_le) j)]
            exact prev.hd_agree n hn_le i m hm j hle r hr
          · obtain rfl : n = N + 1 := by omega
            rw [dyadicStepLpSep_congr (N + 1) (congrFun (extendLevelSep_top prev.E ENext) i)
              _ (hENext_meas i)]
            by_cases hm_le : m ≤ N
            · rw [dyadicStepLpSep_congr m
                (congrFun (extendLevelSep_of_le prev.E ENext hm_le) j)
                _ (prev.hE_meas m hm_le j)]
              have hrN : r < N + 4 := by omega
              have hbis := hA_bisect_idx (Sum.inr ⟨r, hrN⟩) i
              dsimp [vecOfIdx] at hbis
              have hle_par : TreeIndex.le ⟨N, parentOf i⟩ ⟨m, j⟩ :=
                (treeIndex_le_succ_left_sep hm_le i j).mp hle
              rw [hbis, prev.hd_agree N le_rfl (parentOf i) m hm_le j hle_par r hr]
            · obtain rfl : m = N + 1 := by omega
              have hij : i = j := treeIndex_le_same_level_sep.mp hle
              subst hij
              rw [dyadicStepLpSep_congr (N + 1) (congrFun (extendLevelSep_top prev.E ENext) i)
                _ (hENext_meas i)]
        hx_sup_le := hExtX (P := fun n v ↦ ∀ t : Fin (2 ^ n) → ℝ,
            ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ) ≤ ‖∑ i : Fin (2 ^ n), t i • v i‖)
          prev.hx_sup_le (fun t ↦ (hxNext.2 t).1)
        hx_le_sup := hExtX (P := fun n v ↦ ∀ t : Fin (2 ^ n) → ℝ,
            ‖∑ i : Fin (2 ^ n), t i • v i‖ ≤
              c * (1 + ε n) * ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ))
          prev.hx_le_sup (fun t ↦ (hxNext.2 t).2) })
    N

private lemma partialTreeSep_agree {α : ℕ → Type*} (F : ∀ N m, m ≤ N → α m)
    (hstep : ∀ N m (hm : m ≤ N), F (N + 1) m (Nat.le_succ_of_le hm) = F N m hm)
    (N m : ℕ) (hm : m ≤ N) : F N m hm = F m m le_rfl := by
  induction N with
  | zero => obtain rfl := Nat.le_zero.mp hm; rfl
  | succ N ih =>
    by_cases h : m ≤ N
    · exact (hstep N m h).trans (ih h)
    · obtain rfl : m = N + 1 := by omega
      rfl

/-- **Separable Hagler–Stegall Tree Theorem (`main.tex:427`)**:
Given `A : L1UnitInterval →L[ℝ] StrongDual ℝ X`, `B : StrongDual ℝ X →L[ℝ] L1UnitInterval` with
`B.comp A = id`, `‖A‖ = 1`, `‖B‖ < c`, positive weights `ε : ℕ → ℝ`, and a dense
sequence `d : ℕ → X` in $B_X$, there exist `(f_{n,i})` and `(x_{n,i})` satisfying all properties of
`haglerStegall_tree` and additionally `wstarDist d (A (f_{n,i})) (A (f_{m,j})) ≤ (1 / 2) ^ (m + 3)`
whenever `TreeIndex.le ⟨n, i⟩ ⟨m, j⟩`. -/
theorem haglerStegall_tree_separable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : L1UnitInterval →L[ℝ] StrongDual ℝ X)
    (B : StrongDual ℝ X →L[ℝ] L1UnitInterval)
    (hBA : B.comp A = ContinuousLinearMap.id ℝ L1UnitInterval)
    (hA_norm : ‖A‖ = 1) {c : ℝ} (hB_norm : ‖B‖ < c)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1) :
    ∃ (f : (n : ℕ) → Fin (2 ^ n) → ℝ → ℝ)
      (hf_mem : ∀ n i, MemLp (f n i) 1 unitIntervalMeasure)
      (x : (n : ℕ) → Fin (2 ^ n) → X),
      (∀ n i t, 0 ≤ f n i t) ∧ (∀ n i, ‖(hf_mem n i).toLp (f n i)‖ = 1) ∧
      (∀ n (i j : Fin (2 ^ n)), i ≠ j → ∀ t, ¬(f n i t ≠ 0 ∧ f n j t ≠ 0)) ∧
      (∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
        m ≤ n → A ((hf_mem n i).toLp (f n i)) (x m j) =
          if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1 else 0) ∧
      (∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
        TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ →
          wstarDist d (A ((hf_mem n i).toLp (f n i))) (A ((hf_mem m j).toLp (f m j))) ≤
            (1 / 2 : ℝ) ^ (m + 3)) ∧
      (∀ n (t : Fin (2 ^ n) → ℝ),
        ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ) ≤ ‖∑ i : Fin (2 ^ n), t i • x n i‖ ∧
        ‖∑ i : Fin (2 ^ n), t i • x n i‖ ≤
          c * (1 + ε n) * ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ)) := by
  classical
  let tree := buildPartialTreeSep A B hBA hA_norm hB_norm hε d
  let E : (n : ℕ) → Fin (2 ^ n) → Set ℝ := fun n i ↦ (tree n).E n le_rfl i
  have hE_meas : ∀ n i, MeasurableSet (E n i) := fun n i ↦ (tree n).hE_meas n le_rfl i
  have hE_disj : ∀ n, Pairwise (Disjoint on E n) := fun n ↦ (tree n).hE_disj n le_rfl
  have hE_val : ∀ n i, unitIntervalMeasure (E n i) = (2⁻¹ : ℝ≥0∞) ^ n := fun n i ↦
    (tree n).hE_val n le_rfl i
  have htree_E_agree : ∀ (N m : ℕ) (hm : m ≤ N) (i : Fin (2 ^ m)),
      (tree N).E m hm i = E m i := fun N m hm i ↦
    congrFun (partialTreeSep_agree (α := fun m' ↦ Fin (2 ^ m') → Set ℝ)
      (fun N' m' hm' ↦ (tree N').E m' hm') (fun N' m' h ↦ by
        dsimp [tree, buildPartialTreeSep]; exact extendLevelSep_of_le _ _ h) N m hm) i
  have htree_x_agree : ∀ (N m : ℕ) (hm : m ≤ N) (j : Fin (2 ^ m)),
      (tree N).x m hm j = (tree m).x m le_rfl j := fun N m hm j ↦
    congrFun (partialTreeSep_agree (α := fun m' ↦ Fin (2 ^ m') → X)
      (fun N' m' hm' ↦ (tree N').x m' hm') (fun N' m' h ↦ by
        dsimp [tree, buildPartialTreeSep]; exact extendLevelSep_of_le _ _ h) N m hm) j
  let f : (n : ℕ) → Fin (2 ^ n) → ℝ → ℝ := fun n i ↦ dyadicStepFunSep n (E n i)
  let x : (n : ℕ) → Fin (2 ^ n) → X := fun n j ↦ (tree n).x n le_rfl j
  refine ⟨f, fun n i ↦ dyadicStepFunSep_memLp n (hE_meas n i), x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i t; dsimp [f, dyadicStepFunSep]; by_cases ht : t ∈ E n i <;> simp [ht, pow_nonneg]
  · intro n i; exact dyadicStepLpSep_norm_one n (hE_meas n i) (hE_val n i)
  · intro n i j hij t ⟨hti, htj⟩
    have hmem_i : t ∈ E n i := by by_contra h; simp [f, dyadicStepFunSep, h] at hti
    have hmem_j : t ∈ E n j := by by_contra h; simp [f, dyadicStepFunSep, h] at htj
    exact Set.disjoint_left.mp (hE_disj n hij) hmem_i hmem_j
  · intro n i m j hmn
    change A (dyadicStepLpSep n (hE_meas n i)) ((tree m).x m le_rfl j) = _
    rw [← htree_x_agree n m hmn j, (tree n).hx_eval_le n le_rfl i m hmn j]
  · intro n i m j hle
    have hmn : m ≤ n := hle.1
    have hnorm_ni : A (dyadicStepLpSep n (hE_meas n i)) ∈ closedBall (0 : StrongDual ℝ X) 1 := by
      simp only [mem_closedBall, dist_zero_right]
      calc ‖A (dyadicStepLpSep n (hE_meas n i))‖
          ≤ ‖A‖ * ‖dyadicStepLpSep n (hE_meas n i)‖ := A.le_opNorm _
        _ = 1 * 1 := by rw [hA_norm, dyadicStepLpSep_norm_one n (hE_meas n i) (hE_val n i)]
        _ = 1 := one_mul 1
    have hnorm_mj : A (dyadicStepLpSep m (hE_meas m j)) ∈ closedBall (0 : StrongDual ℝ X) 1 := by
      simp only [mem_closedBall, dist_zero_right]
      calc ‖A (dyadicStepLpSep m (hE_meas m j))‖
          ≤ ‖A‖ * ‖dyadicStepLpSep m (hE_meas m j)‖ := A.le_opNorm _
        _ = 1 * 1 := by rw [hA_norm, dyadicStepLpSep_norm_one m (hE_meas m j) (hE_val m j)]
        _ = 1 := one_mul 1
    have hagree : ∀ r < m + 4,
        A (dyadicStepLpSep n (hE_meas n i)) (d r) =
          A (dyadicStepLpSep m (hE_meas m j)) (d r) := fun r hr ↦ by
      have h1 := (tree n).hd_agree n le_rfl i m hmn j hle r hr
      rwa [dyadicStepLpSep_congr m (htree_E_agree n m hmn j) _ (hE_meas m j)] at h1
    calc wstarDist d (A (dyadicStepLpSep n (hE_meas n i))) (A (dyadicStepLpSep m (hE_meas m j)))
        ≤ (1 / 2 : ℝ) ^ (m + 4) * 2 := wstarDist_tail_bound hd_norm hnorm_ni hnorm_mj hagree
      _ = (1 / 2 : ℝ) ^ (m + 3) := by rw [pow_succ']; ring
  · intro n t; exact ⟨(tree n).hx_sup_le n le_rfl t, (tree n).hx_le_sup n le_rfl t⟩

end SeparableHaglerStegallTree

end Papers.arxiv_2108_03057

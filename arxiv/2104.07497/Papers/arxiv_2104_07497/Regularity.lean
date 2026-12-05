module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Debnath, Debdas Ghosh, Radko
   Mesiar, Ram Surat Chauhan, "Generalized-Hukuhara Subgradient and its Application in
   Optimization Problem with Interval-valued Functions", arXiv:2104.07497 (v1),
   https://arxiv.org/abs/2104.07497. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07497.MaxFormula

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity, Boundedness, Closedness, and `gH`-Lipschitz Continuity of `gH`-Subdifferentials

This module formalizes the subdifferential boundedness, sequential closedness, and `gH`-Lipschitz
continuity results of Debnath, Ghosh, Mesiar, and Chauhan (`arXiv:2104.07497v1`, Section 3,
lines 806--989, and Appendices G--J) under standard Lean axioms:

1. **Weighting map `wmap` and norm bridges (Appendices G--H)**:
   * `wmap`: the convex-combination map sending `A : Fin n → NonemptyInterval ℝ` to
     `(w * (A i).fst + (1 - w) * (A i).snd)_i` for `w ∈ [0, 1]`.
   * Sharp `inner_wmap_le_of_compLe`, nonnegative-constant `2 * c` corollary
     `inner_wmap_le_two_mul_of_compLe`, and counterexample `exists_inner_wmap_gt_two_mul` when
     `c < 0`.
   * Two-weight boundedness bridge `intervalVecNorm_le_of_wmap_bound` (`w = 1` and `w = 0`), plus
     `exists_unbounded_intervalVecNorm_of_bounded_wmap`.
2. **Boundedness and sequential closedness**:
   * Counterexample `exists_unbounded_subgradient_union_on_compact` on compact convex `[0, 1]` for
     the constant zero IVF, and repaired interior compactness theorems
     `isBounded_subdifferential_image_of_compact_subset_interior` and
     `isBounded_subdifferential_set_of_compact_subset_interior`.
   * Sequential closedness `convergesToGH_mem_ghSubdiffVec` of `ghSubdiffVec` under
     `ConvergesToGH` (complementing topological closedness `isClosed_ghSubdiffVec`).
3. **`gH`-Lipschitz continuity and Appendices I--J**:
   * `compLe_intervalDot_pure_intervalVecNorm`, `norm_markovSub_le_of_compLe`, and
     `isGHLipschitzOn_of_markovSub_compLe`.
   * Parabolic-wedge counterexample `exists_compact_convex_everywhere_subdiff_not_ghLipschitz` in
     `ℝ²`, alongside repaired theorems `isGHLipschitzOn_of_compact_subset_interior` and
     `isGHLipschitzOn_of_uniformly_bounded_subgradients`.

## Main declarations

* `Papers.arxiv_2104_07497.wmap`, `Papers.arxiv_2104_07497.inner_wmap_le_of_compLe`,
  `Papers.arxiv_2104_07497.exists_inner_wmap_gt_two_mul`,
  `Papers.arxiv_2104_07497.intervalVecNorm_le_of_wmap_bound`,
  `Papers.arxiv_2104_07497.exists_unbounded_intervalVecNorm_of_bounded_wmap`.
* `Papers.arxiv_2104_07497.exists_unbounded_subgradient_union_on_compact`,
  `Papers.arxiv_2104_07497.isBounded_subdifferential_image_of_compact_subset_interior`,
  `Papers.arxiv_2104_07497.isBounded_subdifferential_set_of_compact_subset_interior`,
  `Papers.arxiv_2104_07497.convergesToGH_mem_ghSubdiffVec`.
* `Papers.arxiv_2104_07497.compLe_intervalDot_pure_intervalVecNorm`,
  `Papers.arxiv_2104_07497.norm_markovSub_le_of_compLe`,
  `Papers.arxiv_2104_07497.isGHLipschitzOn_of_markovSub_compLe`,
  `Papers.arxiv_2104_07497.exists_compact_convex_everywhere_subdiff_not_ghLipschitz`,
  `Papers.arxiv_2104_07497.isGHLipschitzOn_of_compact_subset_interior`,
  `Papers.arxiv_2104_07497.isGHLipschitzOn_of_uniformly_bounded_subgradients`.

## Source correspondence

* ``, `` / ``, `` / ``:
  `wmap`, `inner_wmap_le_of_compLe`, `intervalVecNorm_le_of_wmap_bound`, and counterexamples.
* ``, ``: `exists_unbounded_subgradient_union_on_compact`,
  `isBounded_subdifferential_image_of_compact_subset_interior`,
  `isBounded_subdifferential_set_of_compact_subset_interior`, `convergesToGH_mem_ghSubdiffVec`
  (with `isClosed_ghSubdiffVec` in `Subdifferential.lean`).
* `` / ``, `` / ``, ``:
  `compLe_intervalDot_pure_intervalVecNorm`, `norm_markovSub_le_of_compLe`,
  `isGHLipschitzOn_of_markovSub_compLe`,
  `exists_compact_convex_everywhere_subdiff_not_ghLipschitz`,
  `isGHLipschitzOn_of_compact_subset_interior`,
  `isGHLipschitzOn_of_uniformly_bounded_subgradients`.

## Formalization Notes

* Lemma 3.3 (``): `d^T \mathcal{W}(\widehat{A}) ≤ c` holds for all `c`, whereas
  `≤ 2c` fails when `c < 0` (`exists_inner_wmap_gt_two_mul`).
* Lemma 3.4 (``): finiteness of `‖\mathcal{W}(\widehat{A})‖` for a single fixed
  weight does not control `‖\widehat{A}‖_{I(ℝ)^n}`
  (`exists_unbounded_intervalVecNorm_of_bounded_wmap`).
* Theorem 3.4 (``): boundedness of the union of subdifferentials over a compact convex
  set fails due to boundary subgradients (`exists_unbounded_subgradient_union_on_compact`); it holds
  over compact subsets of the interior.
* Theorem 3.6 (``): pointwise existence of `gH`-subgradients on a compact convex set
  does not imply `gH`-Lipschitz continuity
  (`exists_compact_convex_everywhere_subdiff_not_ghLipschitz`); it holds on compact subsets of the
  interior or when subgradients are uniformly bounded.
-/

@[expose] public section

open Set Filter Topology NonemptyInterval Metric
open scoped Pointwise InnerProductSpace

namespace Papers.arxiv_2104_07497

/-! ### Weighting Map `wmap` and Norm Bridges (Appendices G--H) -/

/-- The convex-combination weighting map `W : I(ℝ)^n → ℝ^n` sending `A` to the vector with
`i`-th coordinate `w * (A i).fst + (1 - w) * (A i).snd`. -/
def wmap {n : ℕ} (w : ℝ) (A : Fin n → NonemptyInterval ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ w * (A i).fst + (1 - w) * (A i).snd

theorem wmap_def {n : ℕ} (w : ℝ) (A : Fin n → NonemptyInterval ℝ) :
    wmap w A =
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ w * (A i).fst + (1 - w) * (A i).snd := rfl

@[simp]
theorem wmap_apply {n : ℕ} (w : ℝ) (A : Fin n → NonemptyInterval ℝ) (i : Fin n) :
    wmap w A i = w * (A i).fst + (1 - w) * (A i).snd := rfl

/-- Sharp upper bound for `wmap`: if `w ∈ [0, 1]` and `intervalDot d A ≼ pure c`, then
`inner ℝ d (wmap w A) ≤ c`. -/
theorem inner_wmap_le_of_compLe {n : ℕ} {w c : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    {d : EuclideanSpace ℝ (Fin n)} {A : Fin n → NonemptyInterval ℝ}
    (h : compLe (intervalDot d A) (pure c)) : inner ℝ d (wmap w A) ≤ c := by
  have hsnd : (intervalDot d A).snd ≤ c := ((compLe_def _ _).mp h).2
  have hs1 : ∑ i : Fin n, d i * (A i).fst ≤ c :=
    (Finset.sum_le_sum fun i _ ↦ le_max_left (d i * (A i).fst) (d i * (A i).snd)).trans
      (by simpa [snd_intervalDot] using hsnd)
  have hs2 : ∑ i : Fin n, d i * (A i).snd ≤ c :=
    (Finset.sum_le_sum fun i _ ↦ le_max_right (d i * (A i).fst) (d i * (A i).snd)).trans
      (by simpa [snd_intervalDot] using hsnd)
  have hw0 : 0 ≤ w := hw.1
  have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  rw [PiLp.inner_apply]
  have hid : ∑ i : Fin n, ⟪d i, wmap w A i⟫_ℝ =
      w * (∑ i : Fin n, d i * (A i).fst) + (1 - w) * (∑ i : Fin n, d i * (A i).snd) := by
    simp only [RCLike.inner_apply, conj_trivial, wmap_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hid]
  nlinarith

/-- Nonnegative-constant corollary matching the `2 * c` bound when `0 ≤ c`. -/
theorem inner_wmap_le_two_mul_of_compLe {n : ℕ} {w c : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hc : 0 ≤ c) {d : EuclideanSpace ℝ (Fin n)} {A : Fin n → NonemptyInterval ℝ}
    (h : compLe (intervalDot d A) (pure c)) : inner ℝ d (wmap w A) ≤ 2 * c :=
  (inner_wmap_le_of_compLe hw h).trans (by linarith)

/-- Counterexample showing that `inner ℝ d (wmap w A) ≤ 2 * c` fails when `c < 0`. -/
theorem exists_inner_wmap_gt_two_mul :
    ∃ (w c : ℝ) (d : EuclideanSpace ℝ (Fin 1)) (A : Fin 1 → NonemptyInterval ℝ),
      w ∈ Icc (0 : ℝ) 1 ∧ compLe (intervalDot d A) (pure c) ∧
        2 * c < inner ℝ d (wmap w A) := by
  let d : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let A : Fin 1 → NonemptyInterval ℝ := fun _ ↦ NonemptyInterval.pure (-1)
  refine ⟨1, -1, d, A, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
  · simp [d, A]
  · simp [d, A, PiLp.inner_apply]

/-- Two-weight boundedness bridge: controlling both `‖wmap 1 A‖` and `‖wmap 0 A‖` bounds
`intervalVecNorm A`. -/
theorem intervalVecNorm_le_of_wmap_bound {n : ℕ} {A : Fin n → NonemptyInterval ℝ} {M₁ M₀ : ℝ}
    (h₁ : ‖wmap 1 A‖ ≤ M₁) (h₀ : ‖wmap 0 A‖ ≤ M₀) :
    intervalVecNorm A ≤ Real.sqrt (M₁ ^ 2 + M₀ ^ 2) := by
  rw [intervalVecNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have h1sq : ∑ i : Fin n, ((A i).fst) ^ 2 ≤ M₁ ^ 2 := by
    have hn1 : ‖wmap 1 A‖ ^ 2 ≤ M₁ ^ 2 := pow_le_pow_left₀ (_root_.norm_nonneg _) h₁ 2
    rw [EuclideanSpace.norm_sq_eq] at hn1
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hn1
    simp [wmap_apply, Real.norm_eq_abs, sq_abs]
  have h0sq : ∑ i : Fin n, ((A i).snd) ^ 2 ≤ M₀ ^ 2 := by
    have hn0 : ‖wmap 0 A‖ ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (_root_.norm_nonneg _) h₀ 2
    rw [EuclideanSpace.norm_sq_eq] at hn0
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hn0
    simp [wmap_apply, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i : Fin n, ‖A i‖ ^ 2 ≤ ((A i).fst) ^ 2 + ((A i).snd) ^ 2 := fun i ↦ by
    rw [NonemptyInterval.norm_eq]
    by_cases hm : |(A i).fst| ≤ |(A i).snd|
    · rw [max_eq_right hm, sq_abs]; linarith [sq_nonneg (A i).fst]
    · rw [max_eq_left (le_of_not_ge hm), sq_abs]; linarith [sq_nonneg (A i).snd]
  calc ∑ i : Fin n, ‖A i‖ ^ 2
      ≤ ∑ i : Fin n, (((A i).fst) ^ 2 + ((A i).snd) ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin n, ((A i).fst) ^ 2) + (∑ i : Fin n, ((A i).snd) ^ 2) := Finset.sum_add_distrib
    _ ≤ M₁ ^ 2 + M₀ ^ 2 := add_le_add h1sq h0sq

/-- Counterexample showing that for every fixed weight `w ∈ [0, 1]`, a sequence `A k` can have
`wmap w (A k) = 0` for all `k` while `intervalVecNorm (A k) → ∞`. -/
theorem exists_unbounded_intervalVecNorm_of_bounded_wmap (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
    ∃ A : ℕ → Fin 1 → NonemptyInterval ℝ,
      (∀ k : ℕ, wmap w (A k) = 0) ∧ ∀ B : ℝ, ∃ k : ℕ, B < intervalVecNorm (A k) := by
  by_cases hw1 : w = 1
  · subst hw1
    let A : ℕ → Fin 1 → NonemptyInterval ℝ := fun k _ ↦ ⟨(0, k), Nat.cast_nonneg k⟩
    refine ⟨A, fun k ↦ by ext i; fin_cases i; simp [A, wmap_apply], fun B ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt B
    refine ⟨k, hk.trans_le ?_⟩
    rw [intervalVecNorm_def, Fin.sum_univ_one, Real.sqrt_sq (NonemptyInterval.norm_nonneg _),
      NonemptyInterval.norm_eq]
    simp [A, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  · have h1mw : 0 < 1 - w := sub_pos.mpr (lt_of_le_of_ne hw.2 hw1)
    let A : ℕ → Fin 1 → NonemptyInterval ℝ := fun k _ ↦
      ⟨(-(1 - w) * k, w * k), by nlinarith [hw.1, h1mw.le, Nat.cast_nonneg (α := ℝ) k]⟩
    refine ⟨A, fun k ↦ by ext i; fin_cases i; simp [A, wmap_apply]; ring, fun B ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (B / (1 - w))
    refine ⟨k, ((div_lt_iff₀' h1mw).mp hk).trans_le ?_⟩
    rw [intervalVecNorm_def, Fin.sum_univ_one, Real.sqrt_sq (NonemptyInterval.norm_nonneg _),
      NonemptyInterval.norm_eq]
    refine le_trans ?_ (le_max_left _ _)
    have hneg : -(1 - w) * (k : ℝ) ≤ 0 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, h1mw.le]
    rw [show (A k 0).fst = -(1 - w) * (k : ℝ) by rfl, abs_of_nonpos hneg]
    linarith

/-! ### Boundedness and Closedness of `gH`-Subdifferentials -/

/-- Counterexample on the compact convex interval `[0, 1]` in `EuclideanSpace ℝ (Fin 1)`: the
constant zero interval-valued function `F = 0` is convex, yet the union of `ghSubdiffVec F X x`
over `x ∈ X` is unbounded in `intervalVecNorm` (at the boundary point `x = 0`, every `[-k, 0]`
belongs to `ghSubdiffVec F X 0`). -/
theorem exists_unbounded_subgradient_union_on_compact :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1))) (F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ),
      X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ IsConvexIVF X F ∧
      ∀ B : ℝ, ∃ x ∈ X, ∃ G ∈ ghSubdiffVec F X x, B < intervalVecNorm G := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) 1}
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun _ ↦ 0
  have hXne : X.Nonempty := ⟨0, by simp [X]⟩
  have hXconv : Convex ℝ X := by
    intro x hx y hy a b ha hb hab
    simp only [X, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  have hXcomp : IsCompact X := by
    let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.trans
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
    have hpre : X = e ⁻¹' Icc (0 : ℝ) 1 := by ext x; simp [X, e]
    rw [hpre]
    exact e.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  have hFconv : IsConvexIVF X F := ⟨hXconv, fun _ _ _ _ _ _ _ _ _ ↦ by simp [F]⟩
  refine ⟨X, F, hXne, hXcomp, hXconv, hFconv, fun B ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt B
  let G : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(-(k : ℝ), 0), neg_nonpos.mpr (Nat.cast_nonneg k)⟩
  have h0X : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]
  refine ⟨0, h0X, G, mem_ghSubdiffVec_iff.mpr ((isGHSubgradientVec_def F X 0 G).mpr
    ⟨h0X, fun y hy ↦ ?_⟩), ?_⟩
  · have hy0 : 0 ≤ y 0 := hy.1
    rw [sub_zero, show y = EuclideanSpace.single 0 (y 0) by ext i; fin_cases i; simp,
      intervalDot_single_left, markovSub_self, smul_of_nonneg hy0, compLe_def]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hy0 (neg_nonpos.mpr (Nat.cast_nonneg k)), by simp [G]⟩
  · refine hk.trans_le ?_
    rw [intervalVecNorm_def, Fin.sum_univ_one, Real.sqrt_sq (NonemptyInterval.norm_nonneg _),
      NonemptyInterval.norm_eq]
    simp [G]

private lemma isBounded_subdifferential_coord_bound {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {δ M : ℝ} (hδ : 0 < δ)
    (hδsub : cthickening δ K ⊆ interior X)
    (hM : ∀ z ∈ cthickening δ K, ‖F z‖ ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K)
    {G : Fin n → NonemptyInterval ℝ}
    (hG : ∀ y ∈ X, compLe (intervalDot (y - x) G) (markovSub (F y) (F x)))
    (i : Fin n) : ‖G i‖ ≤ 2 * M / δ := by
  have hx_thick : x ∈ cthickening δ K := self_subset_cthickening K hx
  let v₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i δ
  let v₂ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (-δ)
  have hv₁_norm : ‖v₁‖ = δ := by
    rw [show v₁ = EuclideanSpace.single i δ from rfl, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos hδ]
  have hv₂_norm : ‖v₂‖ = δ := by
    rw [show v₂ = EuclideanSpace.single i (-δ) from rfl, PiLp.norm_single, Real.norm_eq_abs,
      abs_neg, abs_of_pos hδ]
  let y₁ : EuclideanSpace ℝ (Fin n) := x + v₁
  let y₂ : EuclideanSpace ℝ (Fin n) := x + v₂
  have hy₁_thick : y₁ ∈ cthickening δ K := by
    refine closedBall_subset_cthickening hx δ ?_
    rw [mem_closedBall, dist_eq_norm, show y₁ - x = v₁ from add_sub_cancel_left x v₁, hv₁_norm]
  have hy₂_thick : y₂ ∈ cthickening δ K := by
    refine closedBall_subset_cthickening hx δ ?_
    rw [mem_closedBall, dist_eq_norm, show y₂ - x = v₂ from add_sub_cancel_left x v₂, hv₂_norm]
  have hG1 := hG y₁ (interior_subset (hδsub hy₁_thick))
  have hG2 := hG y₂ (interior_subset (hδsub hy₂_thick))
  rw [show y₁ - x = v₁ from add_sub_cancel_left x v₁, intervalDot_single_left i δ G,
    smul_of_nonneg hδ.le, compLe_def] at hG1
  rw [show y₂ - x = v₂ from add_sub_cancel_left x v₂, intervalDot_single_left i (-δ) G,
    smul_of_nonpos (neg_nonpos.mpr hδ.le), compLe_def] at hG2
  have hbd : ∀ z ∈ cthickening δ K, ‖markovSub (F z) (F x)‖ ≤ 2 * M := fun z hz ↦ by
    rw [norm_markovSub]
    calc dist (F z) (F x) ≤ dist (F z) 0 + dist (F x) 0 := dist_triangle_right _ _ _
      _ = ‖F z‖ + ‖F x‖ := by simp [norm_eq_dist_zero]
      _ ≤ M + M := add_le_add (hM z hz) (hM x hx_thick)
      _ = 2 * M := by ring
  have hbd1 := hbd y₁ hy₁_thick
  have hbd2 := hbd y₂ hy₂_thick
  have h1a : δ * (G i).fst ≤ 2 * M :=
    hG1.1.trans ((le_abs_self _).trans ((abs_fst_le_norm _).trans hbd1))
  have h1b : δ * (G i).snd ≤ 2 * M :=
    hG1.2.trans ((le_abs_self _).trans ((abs_snd_le_norm _).trans hbd1))
  have h2a : (-δ) * (G i).snd ≤ 2 * M :=
    hG2.1.trans ((le_abs_self _).trans ((abs_fst_le_norm _).trans hbd2))
  have h2b : (-δ) * (G i).fst ≤ 2 * M :=
    hG2.2.trans ((le_abs_self _).trans ((abs_snd_le_norm _).trans hbd2))
  rw [NonemptyInterval.norm_eq]
  have h1c : -(2 * M / δ) ≤ (G i).fst := by
    rw [← neg_div, div_le_iff₀ hδ]
    linarith
  have h1d : (G i).fst ≤ 2 * M / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have h2c : -(2 * M / δ) ≤ (G i).snd := by
    rw [← neg_div, div_le_iff₀ hδ]
    linarith
  have h2d : (G i).snd ≤ 2 * M / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  exact max_le (abs_le.mpr ⟨h1c, h1d⟩) (abs_le.mpr ⟨h2c, h2d⟩)

/-- Uniform subgradient norm bound on compact interior subsets: if `F` is a convex interval-valued
function on `X` and `K` is compact with `K ⊆ interior X`, then `ghSubdiffVec F X x` is uniformly
bounded in `intervalVecNorm` over `x ∈ K`. -/
theorem isBounded_subdifferential_image_of_compact_subset_interior {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    (hF : IsConvexIVF X F) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKX : K ⊆ interior X) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ∀ G ∈ ghSubdiffVec F X x, intervalVecNorm G ≤ R := by
  obtain ⟨δ, hδ, hδsub⟩ := hK.exists_cthickening_subset_open isOpen_interior hKX
  have hcomp : IsCompact (cthickening δ K) := hK.cthickening
  have hcont_norm : ContinuousOn (fun z ↦ ‖F z‖) (cthickening δ K) := by
    have hc : ContinuousOn F (cthickening δ K) := hF.continuousOn_interior.mono hδsub
    simp_rw [norm_eq_dist_zero]
    exact fun x hx ↦ (hc x hx).dist continuousWithinAt_const
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hcont_norm
  let M : ℝ := max M₀ 0
  have hM : ∀ z ∈ cthickening δ K, ‖F z‖ ≤ M := fun z hz ↦ by
    have h1 := hM₀ z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (NonemptyInterval.norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  refine ⟨(n : ℝ) * (2 * M / δ), by positivity, fun x hx G hG ↦ ?_⟩
  have hGdom := ((isGHSubgradientVec_def F X x G).mp (mem_ghSubdiffVec_iff.mp hG)).2
  calc intervalVecNorm G ≤ ∑ i : Fin n, ‖G i‖ := intervalVecNorm_le_sum_norm G
    _ ≤ ∑ _i : Fin n, (2 * M / δ) := Finset.sum_le_sum fun i _ ↦
        isBounded_subdifferential_coord_bound hδ hδsub hM hx hGdom i
    _ = (n : ℝ) * (2 * M / δ) := by simp

/-- Bornology boundedness of `⋃ x ∈ K, ghSubdiffVec F X x` in `Fin n → NonemptyInterval ℝ` for any
convex interval-valued function `F` on `X` and compact subset `K ⊆ interior X`. -/
theorem isBounded_subdifferential_set_of_compact_subset_interior {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    (hF : IsConvexIVF X F) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKX : K ⊆ interior X) :
    Bornology.IsBounded (⋃ x ∈ K, ghSubdiffVec F X x) := by
  obtain ⟨R, hR, hbd⟩ := isBounded_subdifferential_image_of_compact_subset_interior hF hK hKX
  refine isBounded_iff_subset_closedBall (0 : Fin n → NonemptyInterval ℝ) |>.mpr ⟨R, ?_⟩
  intro G hG
  rcases mem_iUnion₂.mp hG with ⟨x, hx, hGx⟩
  rw [mem_closedBall, dist_pi_le_iff hR]
  intro i
  rw [Pi.zero_apply, ← norm_eq_dist_zero]
  exact (norm_apply_le_intervalVecNorm G i).trans (hbd x hx G hGx)

/-- Sequential closedness of `ghSubdiffVec F X x₀` under `ConvergesToGH`. -/
theorem convergesToGH_mem_ghSubdiffVec {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {G : ℕ → Fin n → NonemptyInterval ℝ} {L : Fin n → NonemptyInterval ℝ}
    (hG : ∀ k : ℕ, G k ∈ ghSubdiffVec F X x₀)
    (hlim : ConvergesToGH G L) : L ∈ ghSubdiffVec F X x₀ :=
  (isClosed_ghSubdiffVec F X x₀).mem_of_tendsto (convergesToGH_iff_tendsto.mp hlim)
    (Eventually.of_forall hG)

/-! ### `gH`-Lipschitz Continuity and Appendices I--J -/

/-- Norm dominance bound for `intervalDot`: `intervalDot x A ≼ ‖x‖ • pure (intervalVecNorm A)`. -/
theorem compLe_intervalDot_pure_intervalVecNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (A : Fin n → NonemptyInterval ℝ) :
    compLe (intervalDot x A) (‖x‖ • pure (intervalVecNorm A)) := by
  refine compLe_trans (compLe_pure_norm (intervalDot x A)) ?_
  rw [smul_pure, compLe_pure_iff]
  exact norm_intervalDot_le x A

/-- Symmetric `markovSub`-dominance by `‖x - y‖ • pure c` yields the metric Lipschitz bound
`‖markovSub (F x) (F y)‖ ≤ c * ‖x - y‖`. -/
theorem norm_markovSub_le_of_compLe {E : Type*} [SeminormedAddCommGroup E]
    {X : Set E} {F : E → NonemptyInterval ℝ} {c : ℝ}
    (h : ∀ x ∈ X, ∀ y ∈ X, compLe (markovSub (F x) (F y)) (‖x - y‖ • pure c)) :
    ∀ x ∈ X, ∀ y ∈ X, ‖markovSub (F x) (F y)‖ ≤ c * ‖x - y‖ := by
  intro x hx y hy
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  rw [smul_pure, compLe_def, fst_markovSub, snd_markovSub] at hxy hyx
  rw [norm_sub_rev y x] at hyx
  change min ((F x).fst - (F y).fst) ((F x).snd - (F y).snd) ≤ ‖x - y‖ * c ∧
    max ((F x).fst - (F y).fst) ((F x).snd - (F y).snd) ≤ ‖x - y‖ * c at hxy
  change min ((F y).fst - (F x).fst) ((F y).snd - (F x).snd) ≤ ‖x - y‖ * c ∧
    max ((F y).fst - (F x).fst) ((F y).snd - (F x).snd) ≤ ‖x - y‖ * c at hyx
  have h1 : |(F x).fst - (F y).fst| ≤ c * ‖x - y‖ := abs_le.mpr
    ⟨by linarith [(le_max_left ((F y).fst - (F x).fst) ((F y).snd - (F x).snd)).trans hyx.2],
      by linarith [(le_max_left ((F x).fst - (F y).fst) ((F x).snd - (F y).snd)).trans hxy.2]⟩
  have h2 : |(F x).snd - (F y).snd| ≤ c * ‖x - y‖ := abs_le.mpr
    ⟨by linarith [(le_max_right ((F y).fst - (F x).fst) ((F y).snd - (F x).snd)).trans hyx.2],
      by linarith [(le_max_right ((F x).fst - (F y).fst) ((F x).snd - (F y).snd)).trans hxy.2]⟩
  rw [norm_markovSub, dist_eq]
  exact max_le h1 h2

/-- Sufficient condition for `IsGHLipschitzOn X F` from symmetric `markovSub`-dominance by
`‖x - y‖ • pure c` with `0 < c`. -/
theorem isGHLipschitzOn_of_markovSub_compLe {E : Type*} [SeminormedAddCommGroup E]
    {X : Set E} {F : E → NonemptyInterval ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ X, ∀ y ∈ X, compLe (markovSub (F x) (F y)) (‖x - y‖ • pure c)) :
    IsGHLipschitzOn X F :=
  ⟨c, hc, norm_markovSub_le_of_compLe h⟩

private lemma parabolicWedge_isCompact :
    IsCompact {p : EuclideanSpace ℝ (Fin 2) |
      0 ≤ p 1 ∧ p 1 ≤ 1 ∧ |p 0| ^ (3 / 2 : ℝ) ≤ p 1} := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ |p 0| ^ (3 / 2 : ℝ) ≤ p 1}
  have hXclosed : IsClosed X := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hpow : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ |p 0| ^ (3 / 2 : ℝ) :=
      Continuous.rpow_const (Continuous.abs h0) fun _ ↦ .inr (by norm_num)
    exact (isClosed_le continuous_const h1).inter
      ((isClosed_le h1 continuous_const).inter (isClosed_le hpow h1))
  have hXbdd : Bornology.IsBounded X := by
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := Real.sqrt 2)).subset
      fun p hp ↦ ?_
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hp1 : |p 1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1], hp.2.1⟩
    have hp0_rpow : |p 0| ^ (3 / 2 : ℝ) ≤ 1 := hp.2.2.trans hp.2.1
    have hp0 : |p 0| ≤ 1 := by
      by_contra hgt
      have hgt1 : 1 < |p 0| ^ (3 / 2 : ℝ) := Real.one_lt_rpow (lt_of_not_ge hgt) (by norm_num)
      linarith
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_two]
    have h0sq : ‖p 0‖ ^ 2 ≤ 1 := by
      simpa [Real.norm_eq_abs] using (sq_le_one_iff_abs_le_one (p 0)).mpr hp0
    have h1sq : ‖p 1‖ ^ 2 ≤ 1 := by
      simpa [Real.norm_eq_abs] using (sq_le_one_iff_abs_le_one (p 1)).mpr hp1
    linarith
  exact Metric.isCompact_of_isClosed_isBounded hXclosed hXbdd

private lemma parabolicWedge_convex :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) |
      0 ≤ p 1 ∧ p 1 ≤ 1 ∧ |p 0| ^ (3 / 2 : ℝ) ≤ p 1} := by
  have hrpow : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) :=
    convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  refine ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2.1, hq.2.1], ?_⟩
  have h1 : |a * p 0 + b * q 0| ^ (3 / 2 : ℝ) ≤ (a * |p 0| + b * |q 0|) ^ (3 / 2 : ℝ) := by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h2 := hrpow.2 (abs_nonneg (p 0)) (abs_nonneg (q 0)) ha hb hab
  simp only [smul_eq_mul] at h2
  exact h1.trans (h2.trans (by nlinarith [hp.2.2, hq.2.2]))

private lemma parabolicWedge_zero_of_snd {p : EuclideanSpace ℝ (Fin 2)}
    (hp : 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ |p 0| ^ (3 / 2 : ℝ) ≤ p 1) (h1 : p 1 = 0) : p 0 = 0 := by
  have hr : |p 0| ^ (3 / 2 : ℝ) ≤ 0 := h1 ▸ hp.2.2
  have h0 : |p 0| ^ (3 / 2 : ℝ) = 0 := le_antisymm hr (Real.rpow_nonneg (abs_nonneg _) _)
  have hp0abs : |p 0| = 0 := by
    by_contra hne
    exact h0.not_gt (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _)
  exact abs_eq_zero.mp hp0abs

private lemma parabolicWedge_convexOn :
    ConvexOn ℝ {p : EuclideanSpace ℝ (Fin 2) |
        0 ≤ p 1 ∧ p 1 ≤ 1 ∧ |p 0| ^ (3 / 2 : ℝ) ≤ p 1}
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0) ^ 2 / p 1) := by
  refine ⟨parabolicWedge_convex, fun p hp q hq a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  rcases hp.1.eq_or_lt with hp1_0 | hp1_pos
  · have hp0 : p 0 = 0 := parabolicWedge_zero_of_snd hp hp1_0.symm
    rw [← hp1_0, hp0]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    · rcases hq.1.eq_or_lt with hq1_0 | hq1_pos
      · have hq0 : q 0 = 0 := parabolicWedge_zero_of_snd hq hq1_0.symm
        simp [← hq1_0, hq0]
      · simp only [mul_zero, zero_add, zero_pow two_ne_zero, zero_div]
        have heq : (b * q 0) ^ 2 / (b * q 1) = b * (q 0 ^ 2 / q 1) := by
          field_simp [hb_pos.ne', hq1_pos.ne']
        rw [heq]
  · rcases hq.1.eq_or_lt with hq1_0 | hq1_pos
    · have hq0 : q 0 = 0 := parabolicWedge_zero_of_snd hq hq1_0.symm
      rw [← hq1_0, hq0]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp
      · simp only [mul_zero, add_zero, zero_pow two_ne_zero, zero_div]
        have heq : (a * p 0) ^ 2 / (a * p 1) = a * (p 0 ^ 2 / p 1) := by
          field_simp [ha_pos.ne', hp1_pos.ne']
        rw [heq]
    · have hden : 0 < a * p 1 + b * q 1 := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hq1_pos
        · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp1_pos) (mul_nonneg hb hq1_pos.le)
      rw [← sub_nonneg]
      have hid : a * (p 0 ^ 2 / p 1) + b * (q 0 ^ 2 / q 1) -
          (a * p 0 + b * q 0) ^ 2 / (a * p 1 + b * q 1) =
          a * b * (p 0 * q 1 - q 0 * p 1) ^ 2 / (p 1 * q 1 * (a * p 1 + b * q 1)) := by
        field_simp [hp1_pos.ne', hq1_pos.ne', hden.ne']
        ring
      rw [hid]
      positivity

/-- Counterexample on the compact convex parabolic wedge
`X = {(u, v) ∈ ℝ² | 0 ≤ v ≤ 1, |u|^(3/2) ≤ v}`: `F(u, v) = pure (u^2 / v)` (with `0 / 0 = 0`)
is convex on `X` and `ghSubdiffVec F X p` is nonempty at every `p ∈ X`, yet `F` is not
`gH`-Lipschitz continuous on `X`. -/
theorem exists_compact_convex_everywhere_subdiff_not_ghLipschitz :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ),
      X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧ IsConvexIVF X F ∧
      (∀ p ∈ X, (ghSubdiffVec F X p).Nonempty) ∧
      ¬ IsGHLipschitzOn X F := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ |p 0| ^ (3 / 2 : ℝ) ≤ p 1}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (p 0) ^ 2 / p 1
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ := fun p ↦ NonemptyInterval.pure (f p)
  have hXne : X.Nonempty := ⟨0, by simp [X, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]⟩
  have hFconv : IsConvexIVF X F :=
    isConvexIVF_iff_endpoints.mpr ⟨parabolicWedge_convexOn, parabolicWedge_convexOn⟩
  refine ⟨X, F, hXne, parabolicWedge_isCompact, parabolicWedge_convex, hFconv, fun p hp ↦ ?_, ?_⟩
  · by_cases hp1 : p 1 = 0
    · have hp0 : p 0 = 0 := parabolicWedge_zero_of_snd hp hp1
      refine ⟨0, mem_ghSubdiffVec_iff.mpr
        ((isGHSubgradientVec_def F X p 0).mpr ⟨hp, fun q hq ↦ ?_⟩)⟩
      simp only [intervalDot_zero_right, F, markovSub_pure, f, hp0, hp1,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero]
      rw [show (0 : NonemptyInterval ℝ) = NonemptyInterval.pure 0 from rfl, compLe_pure_iff]
      exact div_nonneg (sq_nonneg _) hq.1
    · have hp1_pos : 0 < p 1 := lt_of_le_of_ne hp.1 (Ne.symm hp1)
      let g0 : ℝ := 2 * p 0 / p 1
      let g1 : ℝ := -((p 0 / p 1) ^ 2)
      let G : Fin 2 → NonemptyInterval ℝ := ![NonemptyInterval.pure g0, NonemptyInterval.pure g1]
      refine ⟨G, mem_ghSubdiffVec_iff.mpr
        ((isGHSubgradientVec_def F X p G).mpr ⟨hp, fun q hq ↦ ?_⟩)⟩
      have hdot : intervalDot (q - p) G =
          NonemptyInterval.pure ((q 0 - p 0) * g0 + (q 1 - p 1) * g1) := by
        rw [intervalDot_def, Fin.sum_univ_two]
        simp [G, NonemptyInterval.smul_pure]
      rw [hdot]
      change compLe (NonemptyInterval.pure ((q 0 - p 0) * g0 + (q 1 - p 1) * g1))
        (markovSub (NonemptyInterval.pure (f q)) (NonemptyInterval.pure (f p)))
      rw [markovSub_pure, compLe_pure_iff, ← sub_nonneg]
      rcases hq.1.eq_or_lt with hq1_0 | hq1_pos
      · have hq0 : q 0 = 0 := parabolicWedge_zero_of_snd hq hq1_0.symm
        have heq : f q - f p - ((q 0 - p 0) * g0 + (q 1 - p 1) * g1) = 0 := by
          simp only [f, ← hq1_0, hq0, g0, g1]
          field_simp [hp1_pos.ne']
          ring
        rw [heq]
      · have hid : f q - f p - ((q 0 - p 0) * g0 + (q 1 - p 1) * g1) =
            (q 0 * p 1 - p 0 * q 1) ^ 2 / (q 1 * p 1 ^ 2) := by
          simp only [f, g0, g1]
          field_simp [hp1_pos.ne', hq1_pos.ne']
          ring
        rw [hid]
        positivity
  · rintro ⟨L, hL, hLip⟩
    let t : ℝ := min 1 (1 / (4 * (L + 1) ^ 2))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_bd : t ≤ 1 / (4 * (L + 1) ^ 2) := min_le_right _ _
    let q : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, t ^ (3 / 2 : ℝ)]
    have hq0 : q 0 = t := rfl
    have hq1 : q 1 = t ^ (3 / 2 : ℝ) := rfl
    have hq_mem : q ∈ X := by
      refine ⟨Real.rpow_nonneg ht_pos.le _, ?_, ?_⟩
      · rw [hq1, ← Real.one_rpow (3 / 2 : ℝ)]
        exact Real.rpow_le_rpow ht_pos.le ht_le_one (by norm_num)
      · rw [hq0, hq1, abs_of_pos ht_pos]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := by
      refine ⟨le_rfl, zero_le_one, ?_⟩
      simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    have hspec := hLip hq_mem h0_mem
    have hF0 : F 0 = 0 := by
      change NonemptyInterval.pure ((0 : ℝ) ^ 2 / 0) = 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
      rfl
    rw [hF0, markovSub_zero, sub_zero] at hspec
    have hfq : ‖F q‖ = Real.sqrt t := by
      change ‖NonemptyInterval.pure (f q)‖ = Real.sqrt t
      rw [norm_pure]
      change |t ^ 2 / t ^ (3 / 2 : ℝ)| = Real.sqrt t
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg ht_pos.le _))]
      have hsq : Real.sqrt t * t ^ (3 / 2 : ℝ) = t ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos,
          show (1 / 2 : ℝ) + 3 / 2 = (2 : ℝ) by norm_num, Real.rpow_two t]
      exact (div_eq_iff (Real.rpow_pos_of_pos ht_pos _).ne').mpr hsq.symm
    have hqnorm : ‖q‖ ≤ 2 * t := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hq0, hq1]
      have hrpow_le : t ^ (3 / 2 : ℝ) ≤ t := by
        simpa using Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le_one
          (by norm_num : (1 : ℝ) ≤ 3 / 2)
      have hsq1 : ‖t‖ ^ 2 = t ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      have hsq2 : ‖t ^ (3 / 2 : ℝ)‖ ^ 2 ≤ t ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
        exact pow_le_pow_left₀ (Real.rpow_nonneg ht_pos.le _) hrpow_le 2
      have hle4 : ‖t‖ ^ 2 + ‖t ^ (3 / 2 : ℝ)‖ ^ 2 ≤ (2 * t) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hle4).trans_eq (Real.sqrt_sq (by linarith))
    have hsqrt_le : Real.sqrt t ≤ 1 / (2 * (L + 1)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * (L + 1)))]
      refine Real.sqrt_le_sqrt (ht_le_bd.trans_eq ?_)
      field_simp [(by positivity : L + 1 ≠ 0)]
      ring
    have hstrict : L * (2 * t) < Real.sqrt t := by
      have h2t : 2 * t = 2 * Real.sqrt t * Real.sqrt t := by
        rw [mul_assoc, Real.mul_self_sqrt ht_pos.le]
      have hcoef : L * (2 * Real.sqrt t) ≤ L / (L + 1) := by
        calc L * (2 * Real.sqrt t) ≤ L * (2 * (1 / (2 * (L + 1)))) := by
              nlinarith [hL, hsqrt_le]
          _ = L / (L + 1) := by field_simp [(by positivity : L + 1 ≠ 0)]
      have hlt1 : L / (L + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc L * (2 * t) = (L * (2 * Real.sqrt t)) * Real.sqrt t := by rw [h2t]; ring
        _ ≤ (L / (L + 1)) * Real.sqrt t :=
            mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
        _ < 1 * Real.sqrt t := mul_lt_mul_of_pos_right hlt1 (Real.sqrt_pos.mpr ht_pos)
        _ = Real.sqrt t := one_mul _
    linarith [mul_le_mul_of_nonneg_left hqnorm hL.le]

private lemma convexOn_increment_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {g : E → ℝ} (hg : ConvexOn ℝ X g)
    {K : Set E} {δ M : ℝ} (hδ : 0 < δ) (hδsub : cthickening δ K ⊆ X)
    (hgM : ∀ z ∈ cthickening δ K, |g z| ≤ M) {u v : E} (hu : u ∈ K) (_hv : v ∈ K)
    (huv_pos : 0 < ‖v - u‖) (huv_lt : ‖v - u‖ < δ) :
    g v - g u ≤ (2 * M / δ) * ‖u - v‖ := by
  let r : ℝ := ‖v - u‖
  let t : ℝ := r / δ
  have ht_pos : 0 < t := div_pos huv_pos hδ
  have ht_lt : t < 1 := (div_lt_one hδ).mpr huv_lt
  let z : E := u + (δ / r) • (v - u)
  have hz_ball : z ∈ closedBall u δ := by
    rw [mem_closedBall, dist_eq_norm, show z - u = (δ / r) • (v - u) from add_sub_cancel_left u _,
      _root_.norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ huv_pos)]
    change (δ / r) * r ≤ δ
    rw [div_mul_cancel₀ δ huv_pos.ne']
  have hu_thick : u ∈ cthickening δ K := self_subset_cthickening K hu
  have hz_thick : z ∈ cthickening δ K := closedBall_subset_cthickening hu δ hz_ball
  have hv_combo : (1 - t) • u + t • z = v := by
    dsimp [z, t]
    rw [smul_add, smul_smul,
      show (r / δ) * (δ / r) = (1 : ℝ) by dsimp [r]; field_simp [huv_pos.ne', hδ.ne'],
      one_smul, sub_smul, one_smul]
    abel
  have hconv := hg.2 (hδsub hu_thick) (hδsub hz_thick) (sub_nonneg.mpr ht_lt.le) ht_pos.le
    (sub_add_cancel 1 t)
  rw [hv_combo, smul_eq_mul, smul_eq_mul] at hconv
  have hdiff : g z - g u ≤ 2 * M := by
    have hzu := (abs_le.mp (hgM z hz_thick)).2
    have hgu := (abs_le.mp (hgM u hu_thick)).1
    linarith
  calc g v - g u ≤ t * (g z - g u) := by linarith
    _ ≤ t * (2 * M) := mul_le_mul_of_nonneg_left hdiff ht_pos.le
    _ = (2 * M / δ) * ‖u - v‖ := by dsimp [t, r]; rw [norm_sub_rev u v]; ring

private lemma isGHLipschitzOn_far_or_near_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {F : E → NonemptyInterval ℝ}
    {K : Set E} {δ M : ℝ} (hδ : 0 < δ)
    (hδsub : cthickening δ K ⊆ interior X)
    (hfst : ConvexOn ℝ X fun x ↦ (F x).fst) (hsnd : ConvexOn ℝ X fun x ↦ (F x).snd)
    (hM : ∀ z ∈ cthickening δ K, ‖F z‖ ≤ M)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ‖markovSub (F x) (F y)‖ ≤ max (2 * M / δ) 1 * ‖x - y‖ := by
  by_cases hxy_eq : x = y
  · subst hxy_eq; simp
  have hr_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy_eq
  by_cases hle : δ ≤ ‖x - y‖
  · have h1 : ‖markovSub (F x) (F y)‖ ≤ 2 * M := by
      rw [norm_markovSub]
      calc dist (F x) (F y) ≤ dist (F x) 0 + dist (F y) 0 := dist_triangle_right _ _ _
        _ = ‖F x‖ + ‖F y‖ := by simp [norm_eq_dist_zero]
        _ ≤ M + M := add_le_add (hM x (self_subset_cthickening K hx))
            (hM y (self_subset_cthickening K hy))
        _ = 2 * M := by ring
    have hMnn : 0 ≤ M := (NonemptyInterval.norm_nonneg (F x)).trans
      (hM x (self_subset_cthickening K hx))
    have h2 : ‖markovSub (F x) (F y)‖ ≤ (2 * M / δ) * ‖x - y‖ := by
      calc ‖markovSub (F x) (F y)‖ ≤ (2 * M / δ) * δ := by
            rw [div_mul_cancel₀ _ hδ.ne']; exact h1
        _ ≤ (2 * M / δ) * ‖x - y‖ := mul_le_mul_of_nonneg_left hle (div_nonneg (by linarith) hδ.le)
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le)
  · have hlt : ‖x - y‖ < δ := lt_of_not_ge hle
    have hXthick : cthickening δ K ⊆ X := hδsub.trans interior_subset
    have hfstM : ∀ z ∈ cthickening δ K, |(F z).fst| ≤ M :=
      fun z hz ↦ (abs_fst_le_norm (F z)).trans (hM z hz)
    have hsndM : ∀ z ∈ cthickening δ K, |(F z).snd| ≤ M :=
      fun z hz ↦ (abs_snd_le_norm (F z)).trans (hM z hz)
    have h1a := convexOn_increment_bound hfst hδ hXthick hfstM hx hy
      (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
    have h1b := convexOn_increment_bound hfst hδ hXthick hfstM hy hx hr_pos hlt
    have h2a := convexOn_increment_bound hsnd hδ hXthick hsndM hx hy
      (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
    have h2b := convexOn_increment_bound hsnd hδ hXthick hsndM hy hx hr_pos hlt
    rw [norm_sub_rev y x] at h1b h2b
    have hfst_abs : |(F x).fst - (F y).fst| ≤ max (2 * M / δ) 1 * ‖x - y‖ :=
      (abs_le.mpr ⟨by linarith, by linarith⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le)
    have hsnd_abs : |(F x).snd - (F y).snd| ≤ max (2 * M / δ) 1 * ‖x - y‖ :=
      (abs_le.mpr ⟨by linarith, by linarith⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le)
    rw [norm_markovSub, dist_eq]
    exact max_le hfst_abs hsnd_abs

/-- Local `gH`-Lipschitz continuity on compact interior subsets: if `F` is a convex interval-valued
function on `X` and `K` is compact with `K ⊆ interior X`, then `F` is `gH`-Lipschitz continuous on
`K`. -/
theorem isGHLipschitzOn_of_compact_subset_interior {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    (hF : IsConvexIVF X F) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKX : K ⊆ interior X) : IsGHLipschitzOn K F := by
  obtain ⟨δ, hδ, hδsub⟩ := hK.exists_cthickening_subset_open isOpen_interior hKX
  have hcomp : IsCompact (cthickening δ K) := hK.cthickening
  have hcont_norm : ContinuousOn (fun z ↦ ‖F z‖) (cthickening δ K) := by
    have hc : ContinuousOn F (cthickening δ K) := hF.continuousOn_interior.mono hδsub
    simp_rw [norm_eq_dist_zero]
    exact fun x hx ↦ (hc x hx).dist continuousWithinAt_const
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hcont_norm
  let M : ℝ := max M₀ 0
  have hM : ∀ z ∈ cthickening δ K, ‖F z‖ ≤ M := fun z hz ↦ by
    have h1 := hM₀ z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (NonemptyInterval.norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  rcases isConvexIVF_iff_endpoints.mp hF with ⟨hfst, hsnd⟩
  exact ⟨max (2 * M / δ) 1, lt_max_of_lt_right zero_lt_one,
    fun _ hx _ hy ↦ isGHLipschitzOn_far_or_near_bound hδ hδsub hfst hsnd hM hx hy⟩

/-- Global `gH`-Lipschitz continuity from uniformly bounded subgradients: if at every `x ∈ X`
there exists `G ∈ ghSubdiffVec F X x` with `intervalVecNorm G ≤ B` (`0 < B`), then `F` is
`gH`-Lipschitz continuous on `X`. -/
theorem isGHLipschitzOn_of_uniformly_bounded_subgradients {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {B : ℝ} (hB : 0 < B)
    (h : ∀ x ∈ X, ∃ G ∈ ghSubdiffVec F X x, intervalVecNorm G ≤ B) :
    IsGHLipschitzOn X F := by
  refine isGHLipschitzOn_of_markovSub_compLe hB fun x hx y hy ↦ ?_
  obtain ⟨G, hGmem, hGB⟩ := h x hx
  have h1 : compLe (intervalDot (y - x) G) (markovSub (F y) (F x)) :=
    ((isGHSubgradientVec_def F X x G).mp (mem_ghSubdiffVec_iff.mp hGmem)).2 y hy
  have h2 : compLe (-markovSub (F y) (F x)) (-intervalDot (y - x) G) :=
    compLe_neg_iff.mpr h1
  rw [← markovSub_comm_neg (F x) (F y), ← intervalDot_neg_left, neg_sub] at h2
  refine compLe_trans h2 (compLe_trans (compLe_intervalDot_pure_intervalVecNorm (x - y) G) ?_)
  rw [smul_pure, smul_pure, compLe_pure_iff]
  exact mul_le_mul_of_nonneg_left hGB (norm_nonneg _)


end Papers.arxiv_2104_07497

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Second Order Transfer
   Equations; and Generalizations to Arbitrary Orders", arXiv:2103.09292,
   https://arxiv.org/abs/2103.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2103_09292.CompositionSequence
public import Papers.arxiv_2103_09292.TransferEquationCore

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Contraction and Convergence of Infinite-Composition Transfer Iteration

This module formalizes Section 4 (``, *Showing convergence of $y_n$*) of James David
Nixon's preprint *Second Order Transfer Equations; and Generalizations to Arbitrary Orders*
(`arXiv:2103.09292v1`), under standard Lean axioms.

Starting from the inductive infinite-composition sequence `iterSeq` constructed in
`Papers.arxiv_2103_09292.CompositionSequence`, we prove the coordinatewise Cauchy Lipschitz
estimates on polydiscs around $A$, the one-step and recursive $N$-step difference bounds on a left
half-strip $\mathcal{S}_J$, the geometric supremum-norm contraction with ratio
$\mu = \frac{(k - 1)\lambda}{1 - \lambda} < 1$, uniform holomorphic convergence on
$\mathcal{S}_J$, rightward analytic continuation across the full horizontal strip $\mathcal{S}$,
independence of the auxiliary initial parameters $w_0 \in \mathcal{G}^{k - 1}$, agreement with the
sub-strip Picard solution from `TransferEquationCore`, and convergence on bounded sub-strips under
compact-set antitone summability.

## Main declarations

* `Papers.arxiv_2103_09292.cauchy_coord_lipschitz` and
  `Papers.arxiv_2103_09292.cauchy_coord_sum_lipschitz`: single-coordinate and coordinate-sum
  Cauchy Lipschitz bounds on `(closedBall A δ)^k`.
* `Papers.arxiv_2103_09292.iterSeq_oneStep_norm_le`, `iterSeq_nStep_norm_le`,
  `iterSeq_sup_contraction`, `iterSeq_tendstoUniformlyOn`: recursive contraction and uniform
  convergence of `iterSeq` on a left half-strip `{s ∈ S | s.re < -J}`.
* `Papers.arxiv_2103_09292.compact_summable_of_leftHalfStrip_summable` and
  `Papers.arxiv_2103_09292.eqOn_transfer_strip`: uniqueness of left-bounded transfer solutions
  on a horizontal strip under left-half-strip summability.
* `Papers.arxiv_2103_09292.exists_transfer_via_infiniteComposition`,
  `Papers.arxiv_2103_09292.exists_transfer_via_infiniteComposition_eq_on`, and
  `Papers.arxiv_2103_09292.exists_secondOrder_transfer_via_infiniteComposition`: global
  existence via infinite-composition iteration, independence of $w_0$, and agreement on $S$ with
  left-bounded sub-strip solutions from `TransferEquationCore`.
* `Papers.arxiv_2103_09292.substrip_shift_summable_of_compact_summable`,
  `Papers.arxiv_2103_09292.substrip_summable_of_compact_summable`, and
  `Papers.arxiv_2103_09292.exists_substrip_transfer_via_infiniteComposition`: reduction from
  compact-set summability to bounded sub-strip left-half-strip summability.

## Source correspondence

* Nixon (`arXiv:2103.09292v1`), Section 4 (``, *Showing convergence of $y_n$*):
  coordinatewise Lipschitz inequalities, $N$-step recursive expansion, geometric contraction
  $\mu = \frac{(k - 1)\lambda}{1 - \lambda} < 1$, uniform convergence on $\mathcal{S}_J$,
  rightward extension to $\mathcal{S}$, and the main $k$-th order existence theorem.

## Formalization Notes

* Section 4 passes from compact-subset summability on $\mathcal{K} \subseteq \mathcal{S}$ to
  uniform left-half-strip summability on $\mathcal{S}_J$; on unbounded strips or without monotone
  decay along real shifts, compact-subset summability is resolved globally in
  `TransferEquationCore` via sub-strip exhaustion, while `substrip_summable_of_compact_summable`
  and `exists_substrip_transfer_via_infiniteComposition` establish direct infinite-composition
  convergence on every bounded sub-strip under antitone majorants, and
  `exists_transfer_via_infiniteComposition_eq_on` identifies both solutions on all of $S$.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2103_09292

/-! ### Cauchy Lipschitz bound, recursive `N`-step contraction, and uniform convergence on `S_J` -/

/-- **Coordinatewise Cauchy Lipschitz estimate**: if `f : (Fin k → ℂ) → ℂ` is holomorphic on
the polydisc `(ball A (2 * δ))^k` and satisfies `‖f w - A‖ ≤ lam * δ / 2` on
`(closedBall A (2 * δ))^k`, then varying coordinate `i` on `closedBall A δ` is `lam`-Lipschitz. -/
theorem cauchy_coord_lipschitz {k : ℕ} {f : (Fin k → ℂ) → ℂ} {A : ℂ} {δ lam : ℝ}
    (hδ : 0 < δ)
    (hf_diff : DifferentiableOn ℂ f (Set.univ.pi fun _ : Fin k ↦ ball A (2 * δ)))
    (hf_bd : ∀ w ∈ Set.univ.pi (fun _ : Fin k ↦ closedBall A (2 * δ)),
      ‖f w - A‖ ≤ lam * δ / 2)
    {u : Fin k → ℂ} (hu : u ∈ Set.univ.pi fun _ : Fin k ↦ closedBall A δ)
    (i : Fin k) {t₁ t₂ : ℂ} (ht₁ : t₁ ∈ closedBall A δ) (ht₂ : t₂ ∈ closedBall A δ) :
    ‖f (Function.update u i t₁) - f (Function.update u i t₂)‖ ≤ lam * ‖t₁ - t₂‖ := by
  let g : ℂ → ℂ := fun t ↦ f (Function.update u i t) - A
  have hmaps_ball : MapsTo (Function.update u i) (ball A (2 * δ))
      (Set.univ.pi fun _ : Fin k ↦ ball A (2 * δ)) := fun w hw j _ ↦ by
    by_cases hji : j = i
    · subst hji; simpa using hw
    · simp only [Function.update_of_ne hji]
      exact closedBall_subset_ball (by linarith) (hu j (mem_univ j))
  have hg_diff : DifferentiableOn ℂ g (ball A (2 * δ)) :=
    (hf_diff.comp (fun t _ ↦ (hasFDerivAt_update u t).differentiableAt.differentiableWithinAt)
      hmaps_ball).sub_const A
  have hg_deriv : ∀ t ∈ closedBall A δ, ‖deriv g t‖ ≤ lam := fun t ht ↦ by
    have hsub : ball t δ ⊆ ball A (2 * δ) :=
      ball_subset_ball' (by rw [mem_closedBall] at ht; linarith)
    rw [norm_deriv_eq_norm_fderiv]
    refine (TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le (hg_diff.mono hsub) hδ
      fun w hw ↦ hf_bd _ fun j hj ↦ ball_subset_closedBall (hmaps_ball (hsub hw) j hj)).trans_eq ?_
    field_simp
  simpa [g] using (convex_closedBall A δ).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ hg_diff.differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) ht)))
    hg_deriv ht₂ ht₁

/-- **Sum-form Cauchy coordinate-Lipschitz estimate** on `(closedBall A δ)^k`. -/
theorem cauchy_coord_sum_lipschitz {k : ℕ} {f : (Fin k → ℂ) → ℂ} {A : ℂ} {δ lam : ℝ}
    (hδ : 0 < δ)
    (hf_diff : DifferentiableOn ℂ f (Set.univ.pi fun _ : Fin k ↦ ball A (2 * δ)))
    (hf_bd : ∀ w ∈ Set.univ.pi (fun _ : Fin k ↦ closedBall A (2 * δ)),
      ‖f w - A‖ ≤ lam * δ / 2)
    {z z' : Fin k → ℂ}
    (hz : z ∈ Set.univ.pi fun _ : Fin k ↦ closedBall A δ)
    (hz' : z' ∈ Set.univ.pi fun _ : Fin k ↦ closedBall A δ) :
    ‖f z - f z'‖ ≤ lam * ∑ i : Fin k, ‖z i - z' i‖ := by
  let blend : ℕ → Fin k → ℂ := fun m i ↦ if (i : ℕ) < m then z i else z' i
  have hblend_mem : ∀ m, blend m ∈ Set.univ.pi fun _ : Fin k ↦ closedBall A δ := fun m i _ ↦ by
    dsimp [blend]; split_ifs
    · exact hz i (mem_univ i)
    · exact hz' i (mem_univ i)
  have hblend0 : blend 0 = z' := by ext i; simp [blend]
  have hblendk : blend k = z := by ext i; simp [blend, i.isLt]
  have hstep : ∀ m (hm : m < k),
      ‖f (blend (m + 1)) - f (blend m)‖ ≤ lam * ‖z ⟨m, hm⟩ - z' ⟨m, hm⟩‖ := fun m hm ↦ by
    let i₀ : Fin k := ⟨m, hm⟩
    have hb0 : blend m = Function.update (blend m) i₀ (z' i₀) := by
      ext j; by_cases hj : j = i₀
      · subst hj; simp [blend, i₀]
      · simp [blend, Function.update_of_ne hj]
    have hb1 : blend (m + 1) = Function.update (blend m) i₀ (z i₀) := by
      ext j; by_cases hj : j = i₀
      · subst hj; simp [blend, i₀]
      · have hjne : (j : ℕ) ≠ m := fun h ↦ hj (Fin.ext h)
        simp [blend, Function.update_of_ne hj, Nat.lt_succ_iff_lt_or_eq.trans (or_iff_left hjne)]
    rw [hb1, hb0, Function.update_idem]
    exact cauchy_coord_lipschitz hδ hf_diff hf_bd (hblend_mem m) i₀
      (hz i₀ (mem_univ i₀)) (hz' i₀ (mem_univ i₀))
  have htelesc : f z - f z' = ∑ m ∈ Finset.range k, (f (blend (m + 1)) - f (blend m)) := by
    rw [← hblendk, ← hblend0]; exact (Finset.sum_range_sub (fun m ↦ f (blend m)) k).symm
  have hrange : Finset.range k =
      (Finset.univ : Finset (Fin k)).map ⟨Fin.val, Fin.val_injective⟩ := by
    ext m; simp only [Finset.mem_range, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun hm ↦ ⟨⟨m, hm⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  have hsum_fin : (∑ m ∈ Finset.range k,
      if hm : m < k then ‖z ⟨m, hm⟩ - z' ⟨m, hm⟩‖ else 0) = ∑ i : Fin k, ‖z i - z' i‖ := by
    rw [hrange, Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  calc ‖f z - f z'‖
      = ‖∑ m ∈ Finset.range k, (f (blend (m + 1)) - f (blend m))‖ := by rw [htelesc]
    _ ≤ ∑ m ∈ Finset.range k, ‖f (blend (m + 1)) - f (blend m)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range k, lam * (if hm : m < k then ‖z ⟨m, hm⟩ - z' ⟨m, hm⟩‖ else 0) :=
        Finset.sum_le_sum fun m hm ↦ by
          have hmk : m < k := Finset.mem_range.mp hm; simpa [hmk] using hstep m hmk
    _ = lam * ∑ m ∈ Finset.range k,
          (if hm : m < k then ‖z ⟨m, hm⟩ - z' ⟨m, hm⟩‖ else 0) := (Finset.mul_sum _ _ _).symm
    _ = lam * ∑ i : Fin k, ‖z i - z' i‖ := by rw [hsum_fin]

section ContractionSec

variable {k : ℕ} (hk : 1 ≤ k) {S G : Set ℂ} (hS : IsHorizontalStrip S) (hG : IsOpen G)
  {A : ℂ} (hA : A ∈ G) {F : ℂ → (Fin k → ℂ) → ℂ}
  (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
    (S ×ˢ Set.univ.pi fun _ ↦ G))
  (hF_maps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → F s z ∈ G)
  {J₀ J : ℝ} (hJJ₀ : J₀ ≤ J)
  (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
    ∀ s ∈ S, s.re < -J₀ → ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)

include hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum

/-- One-step difference bound for `iterSeq` (`1 ≤ n`):
`‖y_{n+1}(s) - y_n(s)‖ ≤ lam * ‖y_{n+1}(s - k) - y_n(s - k)‖ +
  lam * ∑ i : Fin (k - 1), ‖y_n(s - k + i + 1) - y_{n-1}(s - k + i + 1)‖`. -/
theorem iterSeq_oneStep_norm_le {δ lam : ℝ} (hδ : 0 < δ)
    (hball : closedBall A (2 * δ) ⊆ G)
    (hsmall : ∀ s ∈ {s ∈ S | s.re < -J},
      ∀ z ∈ Set.univ.pi (fun _ : Fin k ↦ closedBall A (2 * δ)),
        ‖F s z - A‖ ≤ min (δ / 4) (lam * δ / 2))
    {w₀ : Fin (k - 1) → ℂ} (hw₀ : ∀ i, w₀ i ∈ G)
    (hinit_maps : MapsTo (iterInit F hk A w₀) {s ∈ S | s.re < -J} (closedBall A (δ / 4)))
    {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ∈ {s ∈ S | s.re < -J}) :
    ‖iterSeq F hk A w₀ (n + 1) s - iterSeq F hk A w₀ n s‖ ≤
      lam * ‖iterSeq F hk A w₀ (n + 1) (s - (k : ℂ)) - iterSeq F hk A w₀ n (s - (k : ℂ))‖ +
        lam * ∑ i : Fin (k - 1),
          ‖iterSeq F hk A w₀ n (s - (k : ℂ) + ((i : ℕ) + 1 : ℂ)) -
            iterSeq F hk A w₀ (n - 1) (s - (k : ℂ) + ((i : ℕ) + 1 : ℂ))‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hprop := fun r ↦ iterSeq_props hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hball
    (fun s' hs' z hz ↦ (hsmall s' hs' z hz).trans (min_le_left _ _)) hw₀ hinit_maps r
  have hsk_SJ : s - (k : ℂ) ∈ {s ∈ S | s.re < -J} := leftHalfStrip_sub_nat hS J hs k
  have hF_coord_diff : DifferentiableOn ℂ (F (s - (k : ℂ)))
      (Set.univ.pi fun _ : Fin k ↦ ball A (2 * δ)) :=
    hF_diff.comp ((differentiable_const _).prodMk differentiable_id).differentiableOn
      fun _ hw ↦ ⟨hsk_SJ.1, fun i _ ↦ hball (ball_subset_closedBall (hw i (mem_univ i)))⟩
  have hball_δ : closedBall A (δ / 4) ⊆ closedBall A δ := closedBall_subset_closedBall (by linarith)
  have hztuple : ∀ r, prependFin hk (iterSeq F hk A w₀ (r + 1) (s - (k : ℂ)))
      (fun i : Fin (k - 1) ↦ iterSeq F hk A w₀ r (s - (k : ℂ) + ((i : ℕ) + 1 : ℂ))) ∈
      Set.univ.pi fun _ : Fin k ↦ closedBall A δ := fun r j _ ↦
    prependFin_mem hk (hball_δ ((hprop (r + 1)).2.1 hsk_SJ))
      (fun i ↦ hball_δ ((hprop r).2.1 (leftHalfStrip_shift_window_one hS J hs i))) j
  rw [(hprop (m + 1)).2.2.2 s hs, (hprop m).2.2.2 s hs]
  refine (cauchy_coord_sum_lipschitz hδ hF_coord_diff
    (fun w hw ↦ (hsmall _ hsk_SJ w hw).trans (min_le_right _ _))
    (hztuple (m + 1)) (hztuple m)).trans_eq ?_
  rw [sum_fin_prependFin hk, mul_add]; rfl

/-- Recursive `N`-step contraction bound for `iterSeq` (`1 ≤ n`):
`‖y_{n+1}(s) - y_n(s)‖ ≤ lam ^ N * ‖y_{n+1}(s - N k) - y_n(s - N k)‖ +
  ((k : ℝ) - 1) * (∑ j ∈ Finset.Icc 1 N, lam ^ j) * sSup_{t ∈ S_J} ‖y_n(t) - y_{n-1}(t)‖`. -/
theorem iterSeq_nStep_norm_le {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 ≤ lam)
    (hball : closedBall A (2 * δ) ⊆ G)
    (hsmall : ∀ s ∈ {s ∈ S | s.re < -J},
      ∀ z ∈ Set.univ.pi (fun _ : Fin k ↦ closedBall A (2 * δ)),
        ‖F s z - A‖ ≤ min (δ / 4) (lam * δ / 2))
    {w₀ : Fin (k - 1) → ℂ} (hw₀ : ∀ i, w₀ i ∈ G)
    (hinit_maps : MapsTo (iterInit F hk A w₀) {s ∈ S | s.re < -J} (closedBall A (δ / 4)))
    {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {s : ℂ} (hs : s ∈ {s ∈ S | s.re < -J}) :
    ‖iterSeq F hk A w₀ (n + 1) s - iterSeq F hk A w₀ n s‖ ≤
      lam ^ N * ‖iterSeq F hk A w₀ (n + 1) (s - ((N * k : ℕ) : ℂ)) -
        iterSeq F hk A w₀ n (s - ((N * k : ℕ) : ℂ))‖ +
      ((k : ℝ) - 1) * (∑ j ∈ Finset.Icc 1 N, lam ^ j) *
        sSup ((fun t ↦ ‖iterSeq F hk A w₀ n t - iterSeq F hk A w₀ (n - 1) t‖) ''
          {s ∈ S | s.re < -J}) := by
  let S_J : Set ℂ := {s ∈ S | s.re < -J}
  let M_n : ℝ := sSup ((fun t ↦ ‖iterSeq F hk A w₀ n t - iterSeq F hk A w₀ (n - 1) t‖) '' S_J)
  have hsmall_q : ∀ s' ∈ S_J, ∀ z ∈ Set.univ.pi (fun _ : Fin k ↦ closedBall A (2 * δ)),
      ‖F s' z - A‖ ≤ δ / 4 := fun s' hs' z hz ↦ (hsmall s' hs' z hz).trans (min_le_left _ _)
  have hbdd : BddAbove ((fun t ↦ ‖iterSeq F hk A w₀ n t - iterSeq F hk A w₀ (n - 1) t‖) '' S_J) :=
    ⟨δ / 2, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸
      iterSeq_diff_le hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hball hsmall_q hw₀ hinit_maps
        n (n - 1) ht⟩
  induction N generalizing s with
  | zero => simp
  | succ N ih =>
    let s' : ℂ := s - ((N * k : ℕ) : ℂ)
    have hs' : s' ∈ S_J := leftHalfStrip_sub_nat hS J hs (N * k)
    have h1 := iterSeq_oneStep_norm_le hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hball
      hsmall hw₀ hinit_maps hn hs'
    have hshift : s' - (k : ℂ) = s - (((N + 1) * k : ℕ) : ℂ) := by dsimp [s']; push_cast; ring
    have hsum_i : ∑ i : Fin (k - 1),
        ‖iterSeq F hk A w₀ n (s' - (k : ℂ) + ((i : ℕ) + 1 : ℂ)) -
          iterSeq F hk A w₀ (n - 1) (s' - (k : ℂ) + ((i : ℕ) + 1 : ℂ))‖ ≤
        ((k : ℝ) - 1) * M_n :=
      (Finset.sum_le_sum fun i _ ↦
        le_csSup hbdd ⟨_, leftHalfStrip_shift_window_one hS J hs' i, rfl⟩).trans_eq
        (by simp [Nat.cast_sub hk, M_n])
    have hstep_s' : ‖iterSeq F hk A w₀ (n + 1) s' - iterSeq F hk A w₀ n s'‖ ≤
        lam * ‖iterSeq F hk A w₀ (n + 1) (s - (((N + 1) * k : ℕ) : ℂ)) -
          iterSeq F hk A w₀ n (s - (((N + 1) * k : ℕ) : ℂ))‖ + lam * (((k : ℝ) - 1) * M_n) := by
      rw [← hshift]; exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_i hlam))
    have hmul : lam ^ N * ‖iterSeq F hk A w₀ (n + 1) s' - iterSeq F hk A w₀ n s'‖ ≤
        lam ^ (N + 1) * ‖iterSeq F hk A w₀ (n + 1) (s - (((N + 1) * k : ℕ) : ℂ)) -
          iterSeq F hk A w₀ n (s - (((N + 1) * k : ℕ) : ℂ))‖ +
        ((k : ℝ) - 1) * lam ^ (N + 1) * M_n :=
      (mul_le_mul_of_nonneg_left hstep_s' (pow_nonneg hlam N)).trans_eq (by ring)
    have hIcc : ∑ j ∈ Finset.Icc 1 (N + 1), lam ^ j =
        (∑ j ∈ Finset.Icc 1 N, lam ^ j) + lam ^ (N + 1) := by
      have hsub : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp), add_comm]
    refine (ih hs).trans (le_trans (add_le_add hmul le_rfl) ?_); rw [hIcc]; linarith

/-- Geometric sup-norm contraction on `S_J`:
`sSup_{S_J} ‖y_{n+1} - y_n‖ ≤ μ * sSup_{S_J} ‖y_n - y_{n-1}‖` where
`μ = ((k : ℝ) - 1) * lam / (1 - lam)`. -/
theorem iterSeq_sup_contraction {δ lam : ℝ} (hδ : 0 < δ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hball : closedBall A (2 * δ) ⊆ G)
    (hsmall : ∀ s ∈ {s ∈ S | s.re < -J},
      ∀ z ∈ Set.univ.pi (fun _ : Fin k ↦ closedBall A (2 * δ)),
        ‖F s z - A‖ ≤ min (δ / 4) (lam * δ / 2))
    {w₀ : Fin (k - 1) → ℂ} (hw₀ : ∀ i, w₀ i ∈ G)
    (hinit_maps : MapsTo (iterInit F hk A w₀) {s ∈ S | s.re < -J} (closedBall A (δ / 4)))
    {n : ℕ} (hn : 1 ≤ n) :
    sSup ((fun t ↦ ‖iterSeq F hk A w₀ (n + 1) t - iterSeq F hk A w₀ n t‖) ''
        {s ∈ S | s.re < -J}) ≤
      (((k : ℝ) - 1) * lam / (1 - lam)) *
        sSup ((fun t ↦ ‖iterSeq F hk A w₀ n t - iterSeq F hk A w₀ (n - 1) t‖) ''
          {s ∈ S | s.re < -J}) := by
  let S_J : Set ℂ := {s ∈ S | s.re < -J}
  let M_n : ℝ := sSup ((fun t ↦ ‖iterSeq F hk A w₀ n t - iterSeq F hk A w₀ (n - 1) t‖) '' S_J)
  let μ : ℝ := ((k : ℝ) - 1) * lam / (1 - lam)
  have hdiff_le := iterSeq_diff_le hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hball
    (fun s' hs' z hz ↦ (hsmall s' hs' z hz).trans (min_le_left _ _)) hw₀ hinit_maps
  obtain ⟨s₀, hs₀⟩ := leftHalfStrip_nonempty hS J
  have hM_nn : 0 ≤ M_n := (norm_nonneg _).trans
    (le_csSup ⟨δ / 2, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hdiff_le n (n - 1) ht⟩ ⟨s₀, hs₀, rfl⟩)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hgeom_le : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, lam ^ j ≤ lam / (1 - lam) := fun N ↦ by
    induction N with
    | zero =>
      rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
      exact div_nonneg hlam0 h1lam.le
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) =
          insert 1 ((Finset.Icc 1 N).map ⟨(· + 1), Nat.succ_injective⟩) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦
          if h : j = 1 then Or.inl h else Or.inr ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩,
          fun h ↦ h.elim (fun h1 ↦ ⟨by omega, by omega⟩) fun ⟨m, hm, hmj⟩ ↦ ⟨by omega, by omega⟩⟩
      have hnot : (1 : ℕ) ∉ (Finset.Icc 1 N).map ⟨(· + 1), Nat.succ_injective⟩ := by
        simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro m _; omega
      have hsplit : ∑ j ∈ Finset.Icc 1 (N + 1), lam ^ j =
          lam + lam * ∑ j ∈ Finset.Icc 1 N, lam ^ j := by
        rw [hIcc, Finset.sum_insert hnot, Finset.sum_map, pow_one, Finset.mul_sum]
        exact congrArg (lam + ·) (Finset.sum_congr rfl fun m _ ↦ by simp [pow_succ'])
      rw [hsplit]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hlam0)).trans_eq ?_
      have hne : 1 - lam ≠ 0 := h1lam.ne'; field_simp; ring
  refine csSup_le ⟨_, s₀, hs₀, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  have hN_bd : ∀ N : ℕ, ‖iterSeq F hk A w₀ (n + 1) s - iterSeq F hk A w₀ n s‖ ≤
      lam ^ N * (δ / 2) + μ * M_n := fun N ↦ by
    have hmul2 : ((k : ℝ) - 1) * (lam / (1 - lam)) = μ := by dsimp [μ]; ring
    exact (iterSeq_nStep_norm_le hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hlam0 hball
      hsmall hw₀ hinit_maps hn N hs).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hdiff_le (n + 1) n (leftHalfStrip_sub_nat hS J hs (N * k)))
          (pow_nonneg hlam0 N))
        (hmul2 ▸ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgeom_le N) hk_nn) hM_nn))
  have htend : Tendsto (fun N : ℕ ↦ lam ^ N * (δ / 2) + μ * M_n) atTop
      (𝓝 (0 * (δ / 2) + μ * M_n)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).mul_const (δ / 2)).add_const (μ * M_n)
  rw [zero_mul, zero_add] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hN_bd)

/-- Uniform convergence of `iterSeq` on `S_J` to a holomorphic function
`y_left : S_J → closedBall A (δ / 4)` satisfying
`y_left(s) = F(s - k, y_left(s - k), ..., y_left(s - 1))` on `S_J`. -/
theorem iterSeq_tendstoUniformlyOn {δ : ℝ} (hδ : 0 < δ) (hball : closedBall A (2 * δ) ⊆ G)
    (hsmall : ∀ s ∈ {s ∈ S | s.re < -J},
      ∀ z ∈ Set.univ.pi (fun _ : Fin k ↦ closedBall A (2 * δ)),
        ‖F s z - A‖ ≤ min (δ / 4) ((1 / (2 * max (2 : ℝ) k)) * δ / 2))
    {w₀ : Fin (k - 1) → ℂ} (hw₀ : ∀ i, w₀ i ∈ G)
    (hinit_maps : MapsTo (iterInit F hk A w₀) {s ∈ S | s.re < -J} (closedBall A (δ / 4))) :
    ∃ y_left : ℂ → ℂ,
      DifferentiableOn ℂ y_left {s ∈ S | s.re < -J} ∧
      MapsTo y_left {s ∈ S | s.re < -J} (closedBall A (δ / 4)) ∧
      TendstoUniformlyOn (iterSeq F hk A w₀) y_left atTop {s ∈ S | s.re < -J} ∧
      (∀ s ∈ {s ∈ S | s.re < -J},
        y_left s = F (s - (k : ℂ)) (fun i : Fin k ↦ y_left (s - (k : ℂ) + i))) := by
  let S_J : Set ℂ := {s ∈ S | s.re < -J}
  let lam : ℝ := 1 / (2 * max (2 : ℝ) k)
  let μ : ℝ := ((k : ℝ) - 1) * lam / (1 - lam)
  have hlam0 : 0 ≤ lam := by positivity
  have hmax2 : (2 : ℝ) ≤ max (2 : ℝ) (k : ℝ) := le_max_left (2 : ℝ) (k : ℝ)
  have hk_le_max : (k : ℝ) ≤ max (2 : ℝ) (k : ℝ) := le_max_right (2 : ℝ) (k : ℝ)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hμ0 : 0 ≤ μ := div_nonneg (mul_nonneg hk_nn hlam0) h1lam.le
  have hμ1 : μ < 1 := by
    rw [div_lt_one h1lam]
    have hklam : (k : ℝ) * lam ≤ 1 / 2 := by
      dsimp [lam]
      calc (k : ℝ) * (1 / (2 * max (2 : ℝ) k))
          = (k : ℝ) / (2 * max (2 : ℝ) k) := by ring
        _ ≤ max (2 : ℝ) k / (2 * max (2 : ℝ) k) :=
          div_le_div_of_nonneg_right hk_le_max (by positivity)
        _ = 1 / 2 := by
          have hpos : (0 : ℝ) < max (2 : ℝ) (k : ℝ) := by linarith
          field_simp
    linarith
  have hsmall_quarter : ∀ s' ∈ S_J,
      ∀ z ∈ Set.univ.pi (fun _ : Fin k ↦ closedBall A (2 * δ)), ‖F s' z - A‖ ≤ δ / 4 :=
    fun s' hs' z hz ↦ (hsmall s' hs' z hz).trans (min_le_left _ _)
  have hdiff_le := iterSeq_diff_le hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hball
    hsmall_quarter hw₀ hinit_maps
  have hstep_geom : ∀ n : ℕ, ∀ s ∈ S_J,
      ‖iterSeq F hk A w₀ (n + 1) s - iterSeq F hk A w₀ n s‖ ≤ μ ^ n * (δ / 2) := by
    intro n; induction n with
    | zero => intro s hs; simpa using hdiff_le 1 0 hs
    | succ n ih =>
      obtain ⟨s₀, hs₀⟩ := leftHalfStrip_nonempty hS J
      have hM_le : sSup ((fun t ↦ ‖iterSeq F hk A w₀ (n + 1) t - iterSeq F hk A w₀ n t‖) '' S_J) ≤
          μ ^ n * (δ / 2) := csSup_le ⟨_, s₀, hs₀, rfl⟩ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ ih t ht
      have hcon := iterSeq_sup_contraction hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hlam0 hlam1
        hball hsmall hw₀ hinit_maps (Nat.succ_pos n)
      intro s hs
      have hbdd : BddAbove
          ((fun t ↦ ‖iterSeq F hk A w₀ (n + 2) t - iterSeq F hk A w₀ (n + 1) t‖) '' S_J) :=
        ⟨δ / 2, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hdiff_le (n + 2) (n + 1) ht⟩
      calc ‖iterSeq F hk A w₀ (n + 2) s - iterSeq F hk A w₀ (n + 1) s‖
          ≤ μ * sSup ((fun t ↦ ‖iterSeq F hk A w₀ (n + 1) t - iterSeq F hk A w₀ n t‖) '' S_J) :=
            (le_csSup hbdd ⟨s, hs, rfl⟩).trans (by simpa using hcon)
        _ ≤ μ * (μ ^ n * (δ / 2)) := mul_le_mul_of_nonneg_left hM_le hμ0
        _ = μ ^ (n + 1) * (δ / 2) := by ring
  let d : ℕ → ℂ → ℂ := fun n s ↦ iterSeq F hk A w₀ (n + 1) s - iterSeq F hk A w₀ n s
  let y_left : ℂ → ℂ := fun s ↦ iterSeq F hk A w₀ 0 s + ∑' n : ℕ, d n s
  have hunif_sum : TendstoUniformlyOn (fun N s ↦ ∑ n ∈ Finset.range N, d n s)
      (fun s ↦ ∑' n : ℕ, d n s) atTop S_J :=
    tendstoUniformlyOn_tsum_nat
      ((summable_geometric_of_lt_one hμ0 hμ1).mul_right (δ / 2)) hstep_geom
  have hunif : TendstoUniformlyOn (iterSeq F hk A w₀) y_left atTop S_J := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_sum ⊢; intro ε hε
    filter_upwards [hunif_sum ε hε] with N hN_bd s hs
    have hsum : (∑ n ∈ Finset.range N, d n s) =
        iterSeq F hk A w₀ N s - iterSeq F hk A w₀ 0 s := by
      simpa only [d] using Finset.sum_range_sub (fun m ↦ iterSeq F hk A w₀ m s) N
    have htele : iterSeq F hk A w₀ N s = iterSeq F hk A w₀ 0 s + ∑ n ∈ Finset.range N, d n s := by
      rw [hsum]; ring
    have hsub_y : y_left s - iterSeq F hk A w₀ N s =
        (∑' n : ℕ, d n s) - ∑ n ∈ Finset.range N, d n s := by
      dsimp only [y_left]; rw [htele]; ring
    rw [dist_eq_norm, hsub_y]
    simpa [dist_eq_norm] using hN_bd s hs
  have hy_diff : DifferentiableOn ℂ y_left S_J := hunif.differentiableOn
    (Eventually.of_forall fun n ↦ (iterSeq_props hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hball
      hsmall_quarter hw₀ hinit_maps n).1) (leftHalfStrip_isOpen hS J)
  have hy_maps : MapsTo y_left S_J (closedBall A (δ / 4)) := fun s hs ↦
    isClosed_closedBall.mem_of_tendsto (hunif.tendsto_at hs)
      (Eventually.of_forall fun n ↦ (iterSeq_props hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hball
        hsmall_quarter hw₀ hinit_maps n).2.1 hs)
  refine ⟨y_left, hy_diff, hy_maps, hunif, fun s hs ↦ ?_⟩
  have hsk_SJ : s - (k : ℂ) ∈ S_J := leftHalfStrip_sub_nat hS J hs k
  have hlhs := (hunif.tendsto_at hs).comp (tendsto_add_atTop_nat 1)
  have harg_lim : Tendsto
      (fun n ↦ prependFin hk (iterSeq F hk A w₀ (n + 1) (s - (k : ℂ)))
        fun i : Fin (k - 1) ↦ iterSeq F hk A w₀ n (s - (k : ℂ) + ((i : ℕ) + 1 : ℂ)))
      atTop (𝓝 (fun i : Fin k ↦ y_left (s - (k : ℂ) + i))) := by
    rw [← prependFin_shift_eq hk y_left y_left (s - (k : ℂ)) (fun _ ↦ rfl)]
    exact (differentiable_prependFin hk).continuous.continuousAt.tendsto.comp
      (Tendsto.prodMk_nhds ((hunif.tendsto_at hsk_SJ).comp (tendsto_add_atTop_nat 1))
        (tendsto_pi_nhds.mpr fun i ↦ hunif.tendsto_at (leftHalfStrip_shift_window_one hS J hs i)))
  have hF_at : ContinuousAt (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (s - (k : ℂ), fun i : Fin k ↦ y_left (s - (k : ℂ) + i)) :=
    hF_diff.continuousOn.continuousAt
      ((hS.isOpen.prod (isOpen_set_pi finite_univ fun _ _ ↦ hG)).mem_nhds
        ⟨hsk_SJ.1, fun i _ ↦ hball (closedBall_subset_closedBall (by linarith)
          (hy_maps (leftHalfStrip_shift_window_fin hS J hs i)))⟩)
  have hF_cont : ContinuousAt (F (s - (k : ℂ))) (fun i : Fin k ↦ y_left (s - (k : ℂ) + i)) :=
    hF_at.comp ((continuous_const (y := s - (k : ℂ))).prodMk continuous_id).continuousAt
  have hrhs : Tendsto (fun n ↦ iterSeq F hk A w₀ (n + 1) s) atTop
      (𝓝 (F (s - (k : ℂ)) (fun i : Fin k ↦ y_left (s - (k : ℂ) + i)))) := by
    have hfun : (fun n ↦ iterSeq F hk A w₀ (n + 1) s) =
        (fun n ↦ F (s - (k : ℂ))
          (prependFin hk (iterSeq F hk A w₀ (n + 1) (s - (k : ℂ)))
            fun i : Fin (k - 1) ↦ iterSeq F hk A w₀ n (s - (k : ℂ) + ((i : ℕ) + 1 : ℂ)))) := by
      funext n
      exact (iterSeq_props hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hball hsmall_quarter
        hw₀ hinit_maps n).2.2.2 s hs
    rw [hfun]; exact hF_cont.tendsto.comp harg_lim
  exact tendsto_nhds_unique hlhs hrhs

end ContractionSec

/-! ### Rightward extension to `S`, `w₀`-independence, and sub-strip connection -/

/-- `S_{J₀}`-uniform summability on a horizontal strip `S` implies compact-`K ⊆ S` summability
for `F`, enabling sub-strip uniqueness `eqOn_transfer_substrip`. -/
theorem compact_summable_of_leftHalfStrip_summable {k : ℕ} {S G : Set ℂ} {A : ℂ}
    {F : ℂ → (Fin k → ℂ) → ℂ} (hS : IsHorizontalStrip S)
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    {J₀ : ℝ}
    (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ S, s.re < -J₀ → ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)
    {K : Set ℂ} (hKS : K ⊆ S) (hK : IsCompact K)
    {N : Set ℂ} (hNG : N ⊆ G) (hN : IsCompact N) :
    ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let M : ℕ := Nat.ceil (max 0 (R + J₀ + 1))
  have hKN_comp : IsCompact (K ×ˢ Set.univ.pi fun _ : Fin k ↦ N) :=
    hK.prod (isCompact_univ_pi fun _ ↦ hN)
  have hbd_j : ∀ j : ℕ,
      ∃ B : ℝ, ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ B := fun j ↦ by
    have hg_cont : ContinuousOn (fun p : ℂ × (Fin k → ℂ) ↦ ‖F (p.1 - (j : ℂ)) p.2 - A‖)
        (K ×ˢ Set.univ.pi fun _ : Fin k ↦ N) :=
      ((hF_diff.continuousOn.comp
        ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
        (by
          rintro ⟨s, z⟩ ⟨hs, hz⟩
          exact ⟨hS.sub_real_mem (hKS hs) j, fun i _ ↦ hNG (hz i (mem_univ i))⟩)).sub
        continuousOn_const).norm
    obtain ⟨B, hB⟩ := (hKN_comp.image_of_continuousOn hg_cont).bddAbove
    exact ⟨B, fun s hs z hz ↦ hB ⟨(s, z), ⟨hs, fun i _ ↦ hz i⟩, rfl⟩⟩
  choose B hB using hbd_j
  obtain ⟨c₀, hc₀, hbound₀⟩ := hF_sum N hNG hN
  refine ⟨fun j ↦ if j ≤ M then B j else c₀ (j - M), ?_, fun j hj s hs z hz ↦ ?_⟩
  · rw [← summable_nat_add_iff (M + 1)]
    have hfun : (fun n ↦ if n + (M + 1) ≤ M then B (n + (M + 1)) else c₀ (n + (M + 1) - M)) =
        fun n ↦ c₀ (n + 1) := by
      funext n
      have h1 : ¬ n + (M + 1) ≤ M := by omega
      have h2 : n + (M + 1) - M = n + 1 := by omega
      simp [h1, h2]
    rw [hfun]; exact (summable_nat_add_iff 1).mpr hc₀
  · by_cases hjM : j ≤ M
    · simp only [hjM, ↓reduceIte]; exact hB j s hs z hz
    · simp only [hjM, ↓reduceIte]
      have hs_norm : s.re ≤ R :=
        (Complex.re_le_norm s).trans (by simpa [mem_closedBall, dist_eq_norm] using hKR hs)
      have hM_ge : R + J₀ + 1 ≤ (M : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
      have hs_re : (s - (M : ℂ)).re < -J₀ := by simp only [sub_re, natCast_re]; linarith
      have hjM_ge : M ≤ j := by omega
      have hshift : s - (j : ℂ) = (s - (M : ℂ)) - ((j - M : ℕ) : ℂ) := by
        push_cast [Nat.cast_sub hjM_ge]; ring
      rw [hshift]
      exact hbound₀ (j - M) (by omega) (s - (M : ℂ)) (by simpa using hS.sub_real_mem (hKS hs) M)
        hs_re z hz

/-- Global uniqueness on a horizontal strip `S` for transfer solutions that enter
`closedBall A δ` on a left half-strip, under `S_{J₀}`-uniform summability. -/
theorem eqOn_transfer_strip {k : ℕ} {S G : Set ℂ} {A : ℂ}
    {F : ℂ → (Fin k → ℂ) → ℂ} (hS : IsHorizontalStrip S)
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    {J₀ : ℝ}
    (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ S, s.re < -J₀ → ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)
    {δ : ℝ} (hδ : 0 < δ) (hN : closedBall A (2 * δ) ⊆ G)
    {y₁ y₂ : ℂ → ℂ}
    (hy₁_eq : ∀ s ∈ S, y₁ (s + (k : ℂ)) = F s (fun i : Fin k ↦ y₁ (s + i)))
    (hy₂_eq : ∀ s ∈ S, y₂ (s + (k : ℂ)) = F s (fun i : Fin k ↦ y₂ (s + i)))
    (hy₁_bd : ∃ J₁ : ℝ, ∀ s ∈ S, s.re < -J₁ → y₁ s ∈ closedBall A δ)
    (hy₂_bd : ∃ J₂ : ℝ, ∀ s ∈ S, s.re < -J₂ → y₂ s ∈ closedBall A δ) :
    Set.EqOn y₁ y₂ S := by
  obtain ⟨l, h, _, hS_eq⟩ := (isHorizontalStrip_iff S).mp hS
  have hF_comp : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j :=
    fun K hKS hK N hNG hN_comp ↦
      compact_summable_of_leftHalfStrip_summable hS hF_diff hF_sum hKS hK hNG hN_comp
  intro s hs
  have hs_lh : l < (s.im : EReal) ∧ (s.im : EReal) < h := by
    rw [hS_eq, Set.mem_ofPred_eq] at hs; exact hs
  obtain ⟨b₁, hlb₁, hb₁s⟩ := EReal.exists_between_coe_real hs_lh.1
  obtain ⟨b₂, hsb₂, hb₂h⟩ := EReal.exists_between_coe_real hs_lh.2
  have hb₁s' : b₁ < s.im := EReal.coe_lt_coe_iff.mp hb₁s
  have hsb₂' : s.im < b₂ := EReal.coe_lt_coe_iff.mp hsb₂
  have hsub_mem : ∀ t : ℂ, b₁ < t.im → t.im < b₂ → t ∈ S := fun t ht₁ ht₂ ↦ by
    rw [hS_eq, Set.mem_ofPred_eq]
    exact ⟨hlb₁.trans (EReal.coe_lt_coe_iff.mpr ht₁), (EReal.coe_lt_coe_iff.mpr ht₂).trans hb₂h⟩
  obtain ⟨J₁, hJ₁⟩ := hy₁_bd; obtain ⟨J₂, hJ₂⟩ := hy₂_bd
  exact eqOn_transfer_substrip hS_eq hF_diff hF_comp hδ hN hlb₁ hb₂h
    (fun t ht₁ ht₂ ↦ hy₁_eq t (hsub_mem t ht₁ ht₂))
    (fun t ht₁ ht₂ ↦ hy₂_eq t (hsub_mem t ht₁ ht₂))
    ⟨J₁, fun t ht₁ ht₂ htre ↦ hJ₁ t (hsub_mem t ht₁ ht₂) htre⟩
    ⟨J₂, fun t ht₁ ht₂ htre ↦ hJ₂ t (hsub_mem t ht₁ ht₂) htre⟩ ⟨hb₁s', hsb₂'⟩

private theorem extend_leftHalfStrip_to_strip {k : ℕ} {S G : Set ℂ} {A : ℂ}
    (hS : IsHorizontalStrip S) {F : ℂ → (Fin k → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    (hF_maps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → F s z ∈ G)
    {δ J : ℝ} (hδ : 0 < δ) (hball : closedBall A (2 * δ) ⊆ G)
    {y_left : ℂ → ℂ}
    (hy_diff : DifferentiableOn ℂ y_left {s ∈ S | s.re < -J})
    (hy_maps : MapsTo y_left {s ∈ S | s.re < -J} (closedBall A (δ / 4)))
    (hy_eq : ∀ s ∈ {s ∈ S | s.re < -J},
      y_left s = F (s - (k : ℂ)) (fun i : Fin k ↦ y_left (s - (k : ℂ) + i))) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y S ∧ MapsTo y S G ∧
      (∀ s ∈ S, y (s + (k : ℂ)) = F s (fun i : Fin k ↦ y (s + i))) ∧
      Set.EqOn y y_left {s ∈ S | s.re < -J} := by
  let extStep : ℕ → ℂ → ℂ :=
    Nat.rec y_left fun _ prev s ↦ F (s - (k : ℂ)) (fun i : Fin k ↦ prev (s - (k : ℂ) + i))
  let S_m : ℕ → Set ℂ := fun m ↦ {s ∈ S | s.re < -J + m}
  have hSm_open : ∀ m, IsOpen (S_m m) := fun m ↦
    hS.isOpen.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hSm_shift : ∀ m s, s ∈ S_m (m + 1) → ∀ i : Fin k, s - (k : ℂ) + (i : ℂ) ∈ S_m m :=
    fun m s hs i ↦ by
      have hshift : s - (k : ℂ) + (i : ℂ) = s + ((-(k : ℝ) + (i : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      refine ⟨hshift ▸ hS.add_real_mem hs.1 _, ?_⟩
      simp only [add_re, sub_re, natCast_re]
      have hi_le : (i : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
      have hsre := hs.2; push_cast at hsre; linarith
  have hext_step_eq : ∀ m : ℕ, ∀ s ∈ S_m m, extStep (m + 1) s = extStep m s := fun m ↦ by
    induction m with
    | zero => intro s hs; exact (hy_eq s ⟨hs.1, by simpa using hs.2⟩).symm
    | succ m ih =>
      intro s hs
      change F (s - (k : ℂ)) (fun i ↦ extStep (m + 1) (s - (k : ℂ) + i)) =
        F (s - (k : ℂ)) (fun i ↦ extStep m (s - (k : ℂ) + i))
      congr 1; ext i; exact ih (s - (k : ℂ) + i) (hSm_shift m s hs i)
  have hext_mono_eq : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → ∀ s ∈ S_m m₁, extStep m₂ s = extStep m₁ s := by
    intro m₁ m₂ hm s hs; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
    induction d with
    | zero => simp
    | succ d ih =>
      have hs_m₂ : s ∈ S_m (m₁ + d) := ⟨hs.1, hs.2.trans_le (by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; push_cast; linarith)⟩
      exact (hext_step_eq (m₁ + d) s hs_m₂).trans ih
  have hext_prop : ∀ m : ℕ,
      DifferentiableOn ℂ (extStep m) (S_m m) ∧ MapsTo (extStep m) (S_m m) G := by
    intro m; induction m with
    | zero =>
      have hS0 : S_m 0 = {s ∈ S | s.re < -J} := by
        ext s; simp only [S_m, Nat.cast_zero, add_zero, Set.mem_ofPred_eq]
      rw [hS0]
      exact ⟨hy_diff, fun s hs ↦ hball (closedBall_subset_closedBall (by linarith) (hy_maps hs))⟩
    | succ m ih =>
      have hpair : DifferentiableOn ℂ
          (fun s : ℂ ↦ (s - (k : ℂ), fun i : Fin k ↦ extStep m (s - (k : ℂ) + i)))
          (S_m (m + 1)) := (differentiable_id.sub_const (k : ℂ)).differentiableOn.prodMk
        (differentiableOn_pi.mpr fun i ↦
          ih.1.comp ((differentiable_id.sub_const _).add_const _).differentiableOn
            fun s hs ↦ hSm_shift m s hs i)
      refine ⟨hF_diff.comp hpair fun s hs ↦ ⟨by simpa using hS.sub_real_mem hs.1 (k : ℝ),
        fun i _ ↦ ih.2 (hSm_shift m s hs i)⟩, fun s hs ↦ hF_maps _
        (by simpa using hS.sub_real_mem hs.1 (k : ℝ)) _ fun i ↦ ih.2 (hSm_shift m s hs i)⟩
  let y : ℂ → ℂ := fun s ↦ extStep (Nat.ceil (max 0 (s.re + J + 1))) s
  have hy_eqOn : ∀ m : ℕ, Set.EqOn y (extStep m) (S_m m) := fun m s hs ↦ by
    let n : ℕ := Nat.ceil (max 0 (s.re + J + 1))
    have hsn : s ∈ S_m n := ⟨hs.1, by
      have hle : s.re + J + 1 ≤ (n : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _); linarith⟩
    exact (hext_mono_eq n (max m n) (le_max_right m n) s hsn).symm.trans
      (hext_mono_eq m (max m n) (le_max_left m n) s hs)
  refine ⟨y, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_,
    fun s hs ↦ hy_eqOn 0 ⟨hs.1, by simpa using hs.2⟩⟩
  · let m : ℕ := Nat.ceil (max 0 (s.re + J + 1))
    have hsm : s ∈ S_m m := ⟨hs, by
      have hle : s.re + J + 1 ≤ (m : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _); linarith⟩
    exact (((hext_prop m).1.differentiableAt ((hSm_open m).mem_nhds hsm)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((hSm_open m).mem_nhds hsm)
        fun t ht ↦ hy_eqOn m ht)).differentiableWithinAt
  · let m : ℕ := Nat.ceil (max 0 (s.re + J + 1))
    have hsm : s ∈ S_m m := ⟨hs, by
      have hle : s.re + J + 1 ≤ (m : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _); linarith⟩
    rw [hy_eqOn m hsm]; exact (hext_prop m).2 hsm
  · let n : ℕ := Nat.ceil (max 0 ((s + (k : ℂ)).re + J + 1))
    have hsk_mem : s + (k : ℂ) ∈ S_m (n + 1) :=
      ⟨by simpa using hS.add_real_mem hs (k : ℝ), by
        have hle : (s + (k : ℂ)).re + J + 1 ≤ (n : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
        push_cast; linarith⟩
    rw [hy_eqOn (n + 1) hsk_mem]
    change F ((s + (k : ℂ)) - (k : ℂ)) (fun i ↦ extStep n ((s + (k : ℂ)) - (k : ℂ) + i)) =
      F s (fun i ↦ y (s + i))
    have hsub_add : (s + (k : ℂ)) - (k : ℂ) = s := by ring
    rw [hsub_add]; congr 1; ext i
    exact (hy_eqOn n (by simpa [hsub_add] using hSm_shift n (s + (k : ℂ)) hsk_mem i)).symm

/-- **Existence via Direct Infinite-Composition Iteration (`k ≥ 1`)**:
Under `S_{J₀}`-uniform summability, `iterSeq F hk A w₀` converges uniformly on a left half-strip
`S_J` and extends rightward across all of `S` to a single holomorphic solution `y : S → G` of
`y (s + k) = F s (fun i ↦ y (s + i))`, independent of the auxiliary parameter `w₀ ∈ G^(k-1)`. -/
theorem exists_transfer_via_infiniteComposition {k : ℕ} (hk : 1 ≤ k) {S G : Set ℂ}
    (hS : IsHorizontalStrip S) (hG : IsOpen G) {A : ℂ} (hA : A ∈ G) {F : ℂ → (Fin k → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    (hF_maps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → F s z ∈ G) {J₀ : ℝ}
    (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ S, s.re < -J₀ → ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j) :
    ∃ y : ℂ → ℂ, ∃ δ : ℝ, 0 < δ ∧ closedBall A (2 * δ) ⊆ G ∧
      DifferentiableOn ℂ y S ∧ MapsTo y S G ∧
      (∀ s ∈ S, y (s + (k : ℂ)) = F s (fun i : Fin k ↦ y (s + i))) ∧
      ∀ w₀ : Fin (k - 1) → ℂ, (∀ i, w₀ i ∈ G) →
        ∃ J ≥ J₀,
          MapsTo y {s ∈ S | s.re < -J} (closedBall A (δ / 4)) ∧
          TendstoUniformlyOn (iterSeq F hk A w₀) y atTop {s ∈ S | s.re < -J} := by
  obtain ⟨δ, hδ, hball⟩ := exists_closedBall_two_mul_subset hG hA
  have hper_w : ∀ w : Fin (k - 1) → ℂ, (∀ i, w i ∈ G) →
      ∃ y_w : ℂ → ℂ, ∃ J_w ≥ J₀,
        DifferentiableOn ℂ y_w S ∧ MapsTo y_w S G ∧
        (∀ s ∈ S, y_w (s + (k : ℂ)) = F s (fun i : Fin k ↦ y_w (s + i))) ∧
        MapsTo y_w {s ∈ S | s.re < -J_w} (closedBall A (δ / 4)) ∧
        TendstoUniformlyOn (iterSeq F hk A w) y_w atTop {s ∈ S | s.re < -J_w} := fun w hw ↦ by
    obtain ⟨J_w, hJJ₀, hsmall, hinit_maps⟩ :=
      exists_iterThreshold hk hS hG hA hF_diff hF_maps hF_sum hδ hball hw
    obtain ⟨y_left, hyl_diff, hyl_maps, hyl_unif, hyl_eq⟩ := iterSeq_tendstoUniformlyOn
      hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hball hsmall hw hinit_maps
    obtain ⟨y_w, hyw_diff, hyw_maps, hyw_eq, hyw_agree⟩ :=
      extend_leftHalfStrip_to_strip hS hF_diff hF_maps hδ hball hyl_diff hyl_maps hyl_eq
    exact ⟨y_w, J_w, hJJ₀, hyw_diff, hyw_maps, hyw_eq,
      fun s hs ↦ by rw [hyw_agree hs]; exact hyl_maps hs,
      hyl_unif.congr_right fun s hs ↦ (hyw_agree hs).symm⟩
  obtain ⟨y, J_A, _, hy_diff, hy_maps, hy_eq, hy_bd, _⟩ := hper_w (fun _ ↦ A) (fun _ ↦ hA)
  refine ⟨y, δ, hδ, hball, hy_diff, hy_maps, hy_eq, fun w₀ hw₀ ↦ ?_⟩
  obtain ⟨y_w, J_w, hJJ₀, _, _, hyw_eq, hyw_bd, hyw_unif⟩ := hper_w w₀ hw₀
  have heqOn : Set.EqOn y y_w S := eqOn_transfer_strip hS hF_diff hF_sum hδ hball hy_eq hyw_eq
    ⟨J_A, fun s hs hre ↦ closedBall_subset_closedBall (by linarith) (hy_bd ⟨hs, hre⟩)⟩
    ⟨J_w, fun s hs hre ↦ closedBall_subset_closedBall (by linarith) (hyw_bd ⟨hs, hre⟩)⟩
  refine ⟨J_w, hJJ₀, fun s hs ↦ ?_, hyw_unif.congr_right fun s hs ↦ (heqOn hs.1).symm⟩
  rw [heqOn hs.1]; exact hyw_bd hs

/-- **Uniqueness bridge to sub-strip left-bounded solutions (`TransferEquationCore`)**:
Under `S_{J₀}`-uniform summability, any global solution `y` of the `k`-th order transfer equation
on `S` that maps a left half-strip `{s ∈ S | s.re < -J₁}` into `closedBall A (δ₁ / 4)` (such as
the solution constructed by `exists_transfer_via_infiniteComposition`) agrees on all of `S` with
any solution `y_core` on `S` that enters `closedBall A δ₂` far to the left on every closed
sub-strip `{s : ℂ | b₁ ≤ s.im ∧ s.im ≤ b₂} ⊆ S` (such as the solution constructed by
`exists_holomorphic_transfer_solution_leftBounded`). -/
theorem exists_transfer_via_infiniteComposition_eq_on {k : ℕ} {S G : Set ℂ} {A : ℂ}
    {F : ℂ → (Fin k → ℂ) → ℂ} (hS : IsHorizontalStrip S)
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    {J₀ : ℝ}
    (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ S, s.re < -J₀ → ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hball₁ : closedBall A (2 * δ₁) ⊆ G)
    (hball₂ : closedBall A (2 * δ₂) ⊆ G)
    {y y_core : ℂ → ℂ}
    (hy_eq : ∀ s ∈ S, y (s + (k : ℂ)) = F s (fun i : Fin k ↦ y (s + i)))
    (hy_bd : ∃ J₁ : ℝ, MapsTo y {s ∈ S | s.re < -J₁} (closedBall A (δ₁ / 4)))
    (hy_core_eq : ∀ s ∈ S, y_core (s + (k : ℂ)) = F s (fun i : Fin k ↦ y_core (s + i)))
    (hy_core_bd : ∀ b₁ b₂ : ℝ, b₁ < b₂ → {s : ℂ | b₁ ≤ s.im ∧ s.im ≤ b₂} ⊆ S →
      ∃ J₂ : ℝ, ∀ s, b₁ < s.im → s.im < b₂ → s.re < -J₂ → y_core s ∈ closedBall A δ₂) :
    Set.EqOn y y_core S := by
  obtain ⟨l, h, _, hS_eq⟩ := (isHorizontalStrip_iff S).mp hS
  let δ : ℝ := max δ₁ δ₂
  have hδ : 0 < δ := lt_max_of_lt_left hδ₁
  have hball : closedBall A (2 * δ) ⊆ G := by
    rcases max_cases δ₁ δ₂ with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> simp only [δ, hmax]
    · exact hball₁
    · exact hball₂
  have hF_comp : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j :=
    fun K hKS hK N hNG hN_comp ↦
      compact_summable_of_leftHalfStrip_summable hS hF_diff hF_sum hKS hK hNG hN_comp
  intro s hs
  have hs_lh : l < (s.im : EReal) ∧ (s.im : EReal) < h := by
    rw [hS_eq, Set.mem_ofPred_eq] at hs; exact hs
  obtain ⟨b₁, hlb₁, hb₁s⟩ := EReal.exists_between_coe_real hs_lh.1
  obtain ⟨b₂, hsb₂, hb₂h⟩ := EReal.exists_between_coe_real hs_lh.2
  have hb₁s' : b₁ < s.im := EReal.coe_lt_coe_iff.mp hb₁s
  have hsb₂' : s.im < b₂ := EReal.coe_lt_coe_iff.mp hsb₂
  have hclosed_sub : {t : ℂ | b₁ ≤ t.im ∧ t.im ≤ b₂} ⊆ S := fun t ht ↦ by
    rw [hS_eq, Set.mem_ofPred_eq]
    exact ⟨hlb₁.trans_le (EReal.coe_le_coe_iff.mpr ht.1),
      (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hb₂h⟩
  have hsub_mem : ∀ t : ℂ, b₁ < t.im → t.im < b₂ → t ∈ S :=
    fun t ht₁ ht₂ ↦ hclosed_sub ⟨ht₁.le, ht₂.le⟩
  obtain ⟨J₁, hJ₁⟩ := hy_bd
  obtain ⟨J₂, hJ₂⟩ := hy_core_bd b₁ b₂ (hb₁s'.trans hsb₂') hclosed_sub
  exact eqOn_transfer_substrip hS_eq hF_diff hF_comp hδ hball hlb₁ hb₂h
    (fun t ht₁ ht₂ ↦ hy_eq t (hsub_mem t ht₁ ht₂))
    (fun t ht₁ ht₂ ↦ hy_core_eq t (hsub_mem t ht₁ ht₂))
    ⟨J₁, fun t ht₁ ht₂ htre ↦ closedBall_subset_closedBall
      (by linarith [le_max_left δ₁ δ₂]) (hJ₁ ⟨hsub_mem t ht₁ ht₂, htre⟩)⟩
    ⟨J₂, fun t ht₁ ht₂ htre ↦ closedBall_subset_closedBall
      (le_max_right δ₁ δ₂) (hJ₂ t ht₁ ht₂ htre)⟩ ⟨hb₁s', hsb₂'⟩

/-- **Existence via Direct Infinite-Composition Iteration (`k = 2`)**:
Second-order specialization yielding a holomorphic solution `y : S → G` of
`y (s + 2) = F s (y s) (y (s + 1))` as the uniform left-half-strip limit of `iterSeq2 F A w₀`
for every `w₀ ∈ G`. -/
theorem exists_secondOrder_transfer_via_infiniteComposition {S G : Set ℂ}
    (hS : IsHorizontalStrip S) (hG : IsOpen G) {A : ℂ} (hA : A ∈ G) {F : ℂ → ℂ → ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ ↦ F p.1 p.2.1 p.2.2) (S ×ˢ G ×ˢ G))
    (hF_maps : ∀ s ∈ S, ∀ z w, z ∈ G → w ∈ G → F s z w ∈ G) {J₀ : ℝ}
    (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ S, s.re < -J₀ → ∀ z ∈ N, ∀ w ∈ N, ‖F (s - j) z w - A‖ ≤ c j) :
    ∃ y : ℂ → ℂ, ∃ δ : ℝ, 0 < δ ∧ closedBall A (2 * δ) ⊆ G ∧
      DifferentiableOn ℂ y S ∧ MapsTo y S G ∧
      (∀ s ∈ S, y (s + 2) = F s (y s) (y (s + 1))) ∧
      ∀ w₀ ∈ G, ∃ J ≥ J₀,
        MapsTo y {s ∈ S | s.re < -J} (closedBall A (δ / 4)) ∧
        TendstoUniformlyOn (iterSeq2 F A w₀) y atTop {s ∈ S | s.re < -J} := by
  obtain ⟨hd, hm, hs⟩ := lift2_leftHalfStrip hF_diff hF_maps hF_sum
  obtain ⟨y, δ, hδ, hball, hy_diff, hy_maps, hy_eq, hconv⟩ :=
    exists_transfer_via_infiniteComposition (Nat.le_succ 1) hS hG hA hd hm hs
  refine ⟨y, δ, hδ, hball, hy_diff, hy_maps, fun s hs_mem ↦ ?_, fun w₀ hw₀ ↦ ?_⟩
  · simpa using hy_eq s hs_mem
  · obtain ⟨J, hJJ₀, hbd, hunif⟩ := hconv (fun _ ↦ w₀) (fun _ ↦ hw₀)
    refine ⟨J, hJJ₀, hbd, ?_⟩
    rw [iterSeq2_def]
    exact hunif

/-- Under the compact-`K ⊆ S` summability hypothesis of `exists_holomorphic_transfer_solution`,
every bounded sub-strip `{s : ℂ | b₁ < s.im ∧ s.im < b₂}` (`l < b₁`, `b₂ < h`) satisfies the
shifted summability bound `‖F (s - j) z - A‖ ≤ c (j + ⌈-s.re⌉)` on `s.re < 0` using
`K = Icc 0 1 ×ℂ Icc b₁ b₂`. -/
theorem substrip_shift_summable_of_compact_summable {k : ℕ} {S G : Set ℂ} {A : ℂ}
    {F : ℂ → (Fin k → ℂ) → ℂ} {l h : EReal}
    (hS : S = {s : ℂ | l < (s.im : EReal) ∧ (s.im : EReal) < h})
    (hF_sum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)
    {b₁ b₂ : ℝ} (hl : l < (b₁ : EReal)) (hh : (b₂ : EReal) < h)
    {N : Set ℂ} (hNG : N ⊆ G) (hN : IsCompact N) :
    ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ {s : ℂ | b₁ < s.im ∧ s.im < b₂}, s.re < 0 →
        ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c (j + Nat.ceil (-s.re)) := by
  let K : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc b₁ b₂
  have hKS : K ⊆ S := fun s hs ↦ by
    rw [hS, Set.mem_ofPred_eq]
    exact ⟨hl.trans_le (EReal.coe_le_coe_iff.mpr hs.2.1),
      (EReal.coe_le_coe_iff.mpr hs.2.2).trans_lt hh⟩
  obtain ⟨c, hc, hbound⟩ := hF_sum K hKS (isCompact_Icc.reProdIm isCompact_Icc) N hNG hN
  refine ⟨c, hc, fun j hj s hs hs_re z hz ↦ ?_⟩
  let m : ℕ := Nat.ceil (-s.re)
  have hm_mem : s + (m : ℂ) ∈ K :=
    ⟨⟨by simp only [add_re, natCast_re]; linarith [Nat.le_ceil (-s.re)],
      by simp only [add_re, natCast_re]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ -s.re)]⟩,
      by simpa using ⟨hs.1.le, hs.2.le⟩⟩
  have hshift : s - (j : ℂ) = (s + (m : ℂ)) - ((j + m : ℕ) : ℂ) := by push_cast; ring
  rw [hshift]; exact hbound (j + m) (by omega) (s + (m : ℂ)) hm_mem z hz

/-- Under compact-`K ⊆ S` summability with an antitone majorant on `K = Icc 0 1 ×ℂ Icc b₁ b₂`,
every bounded sub-strip `U = {s : ℂ | b₁ < s.im ∧ s.im < b₂}` (`l < b₁`, `b₂ < h`) satisfies
`U_0`-uniform summability (`J₀ = 0`). -/
theorem substrip_summable_of_compact_summable {k : ℕ} {S G : Set ℂ} {A : ℂ}
    {F : ℂ → (Fin k → ℂ) → ℂ} {l h : EReal}
    (hS : S = {s : ℂ | l < (s.im : EReal) ∧ (s.im : EReal) < h})
    (hF_sum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ Antitone c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)
    {b₁ b₂ : ℝ} (hl : l < (b₁ : EReal)) (hh : (b₂ : EReal) < h) :
    ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ {s : ℂ | b₁ < s.im ∧ s.im < b₂}, s.re < -(0 : ℝ) →
          ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j := by
  intro N hNG hN
  let K : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc b₁ b₂
  have hKS : K ⊆ S := fun s hs ↦ by
    rw [hS, Set.mem_ofPred_eq]
    exact ⟨hl.trans_le (EReal.coe_le_coe_iff.mpr hs.2.1),
      (EReal.coe_le_coe_iff.mpr hs.2.2).trans_lt hh⟩
  obtain ⟨c, hc, hc_anti, hbound⟩ := hF_sum K hKS (isCompact_Icc.reProdIm isCompact_Icc) N hNG hN
  refine ⟨c, hc, fun j hj s hs hs_re z hz ↦ ?_⟩
  let m : ℕ := Nat.ceil (-s.re)
  have hm_mem : s + (m : ℂ) ∈ K :=
    ⟨⟨by simp only [add_re, natCast_re]; linarith [Nat.le_ceil (-s.re)],
      by simp only [add_re, natCast_re]
         linarith [Nat.ceil_lt_add_one (by linarith [hs_re] : 0 ≤ -s.re)]⟩,
      by simpa using ⟨hs.1.le, hs.2.le⟩⟩
  have hshift : s - (j : ℂ) = (s + (m : ℂ)) - ((j + m : ℕ) : ℂ) := by push_cast; ring
  rw [hshift]
  exact (hbound (j + m) (by omega) (s + (m : ℂ)) hm_mem z hz).trans (hc_anti (Nat.le_add_right j m))

/-- Direct infinite-composition convergence on every bounded sub-strip `U = {b₁ < s.im < b₂}`
under compact-`K ⊆ S` antitone summability. -/
theorem exists_substrip_transfer_via_infiniteComposition {k : ℕ} (hk : 1 ≤ k) {S G : Set ℂ}
    {A : ℂ} {F : ℂ → (Fin k → ℂ) → ℂ} {l h : EReal}
    (hS : S = {s : ℂ | l < (s.im : EReal) ∧ (s.im : EReal) < h})
    (hG : IsOpen G) (hA : A ∈ G)
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    (hF_maps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → F s z ∈ G)
    (hF_sum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ Antitone c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)
    {b₁ b₂ : ℝ} (hl : l < (b₁ : EReal)) (hb : b₁ < b₂) (hh : (b₂ : EReal) < h) :
    ∃ y : ℂ → ℂ, ∃ δ : ℝ, 0 < δ ∧ closedBall A (2 * δ) ⊆ G ∧
      DifferentiableOn ℂ y {s : ℂ | b₁ < s.im ∧ s.im < b₂} ∧
      MapsTo y {s : ℂ | b₁ < s.im ∧ s.im < b₂} G ∧
      (∀ s, b₁ < s.im → s.im < b₂ → y (s + (k : ℂ)) = F s (fun i : Fin k ↦ y (s + i))) ∧
      ∀ w₀ : Fin (k - 1) → ℂ, (∀ i, w₀ i ∈ G) →
        ∃ J ≥ (0 : ℝ),
          MapsTo y {s : ℂ | (b₁ < s.im ∧ s.im < b₂) ∧ s.re < -J} (closedBall A (δ / 4)) ∧
          TendstoUniformlyOn (iterSeq F hk A w₀) y atTop
            {s : ℂ | (b₁ < s.im ∧ s.im < b₂) ∧ s.re < -J} := by
  let U : Set ℂ := {s : ℂ | b₁ < s.im ∧ s.im < b₂}
  have hU_sub : U ⊆ S := fun s hs ↦ by
    rw [hS, Set.mem_ofPred_eq]
    exact ⟨hl.trans (EReal.coe_lt_coe_iff.mpr hs.1), (EReal.coe_lt_coe_iff.mpr hs.2).trans hh⟩
  obtain ⟨y, δ, hδ, hball, hy_diff, hy_maps, hy_eq, hconv⟩ :=
    exists_transfer_via_infiniteComposition hk (isHorizontalStrip_Ioo hb) hG hA
      (hF_diff.mono (prod_mono hU_sub subset_rfl))
      (fun s hs ↦ hF_maps s (hU_sub hs))
      (substrip_summable_of_compact_summable hS hF_sum hl hh)
  exact ⟨y, δ, hδ, hball, hy_diff, hy_maps, fun s h1 h2 ↦ hy_eq s ⟨h1, h2⟩, hconv⟩

end Papers.arxiv_2103_09292

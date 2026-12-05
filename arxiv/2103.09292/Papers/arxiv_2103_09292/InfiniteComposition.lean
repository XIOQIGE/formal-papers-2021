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
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Infinite Compositions of Holomorphic Functions

This module formalizes Section 1's finite inner composition operator `compLen` and Section 2's
infinite composition convergence theorem (``) from James David Nixon's preprint
*Second Order Transfer Equations; and Generalizations to Arbitrary Orders* (`arXiv:2103.09292v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_09292.compLen`: finite right-nested composition
  `H n s (H (n + 1) s (... H (n + k - 1) s z))`.
* `Papers.arxiv_2103_09292.compLen_add`, `compLen_succ_right`, `mapsTo_compLen`,
  `differentiableOn_compLen`: algebraic, mapping, and holomorphy API for `compLen`.
* `Papers.arxiv_2103_09292.norm_compLen_sub_le`, `norm_compLen_sub_lt`: tail closeness on
  an invariant neighborhood of `A`.
* `Papers.arxiv_2103_09292.summable_sSup_iff_exists_summable_bound`: equivalence between the
  supremum-norm series assumption and existence of a summable majorant `c`.
* `Papers.arxiv_2103_09292.thmA_locallyUniform`: repaired convergence theorem giving locally
  uniform convergence on `S ×ˢ G` to a holomorphic limit `F : ℂ → ℂ` mapping `S` into `G`.
* `Papers.arxiv_2103_09292.thmA_uniform_of_small`, `thmA_uniform_of_mapsTo_compact`,
  `thmA_uniform_univ`: global uniform convergence on `S ×ˢ N` under smallness, compact-image
  preservation, or `G = Set.univ`.

## Source correspondence

* Section 1 (``): finite composition operator `compLen` and Theorem ``.
* Section 2: proof via tail estimates, Cauchy's derivative bound (Schwarz lemma), uniform Cauchy
  convergence at `z = A`, and composition with the finite prefix `compLen H 1 (N₀ - 1)`.

## Formalization Notes

When `G` is a proper open subset of `ℂ` (such as `ℂ \ {0}`), uniform convergence on `S ×ˢ N`
over all `s ∈ S` can fail if an initial factor `H j` approaches `∂G` as `s` varies in `S`;
locally uniform convergence on `S ×ˢ G` holds unconditionally, while global uniform convergence
on `S ×ˢ N` holds under `G = Set.univ`, a compact-image hypothesis, or uniform tail smallness
from `j = 1`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2103_09292

/-! ### Finite inner composition operator -/

/-- Finite inner (right-nested) composition operator of length `k` starting at index `n`:
`compLen H n k s z = H n s (H (n + 1) s (... (H (n + k - 1) s z)))`. -/
@[expose] def compLen (H : ℕ → ℂ → ℂ → ℂ) (n : ℕ) : ℕ → ℂ → ℂ → ℂ
  | 0, _, z => z
  | k + 1, s, z => H n s (compLen H (n + 1) k s z)

/-- Unfolding lemma for `compLen` at length `0`. -/
@[simp]
theorem compLen_zero (H : ℕ → ℂ → ℂ → ℂ) (n : ℕ) (s z : ℂ) :
    compLen H n 0 s z = z := rfl

/-- Unfolding lemma for `compLen` at successor length on the left. -/
@[simp]
theorem compLen_succ (H : ℕ → ℂ → ℂ → ℂ) (n k : ℕ) (s z : ℂ) :
    compLen H n (k + 1) s z = H n s (compLen H (n + 1) k s z) := rfl

/-- Unfolding lemma for `compLen` at length `1`. -/
@[simp]
theorem compLen_one (H : ℕ → ℂ → ℂ → ℂ) (n : ℕ) (s z : ℂ) :
    compLen H n 1 s z = H n s z := rfl

/-- Splitting a finite composition of length `a + b` into an outer prefix of length `a` and an
inner tail of length `b`. -/
theorem compLen_add (H : ℕ → ℂ → ℂ → ℂ) (n a b : ℕ) (s z : ℂ) :
    compLen H n (a + b) s z = compLen H n a s (compLen H (n + a) b s z) := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, compLen_succ, ih (n + 1), compLen_succ]
    congr 2
    ring_nf

/-- Appending one factor on the right (inner) end of `compLen`. -/
theorem compLen_succ_right (H : ℕ → ℂ → ℂ → ℂ) (n k : ℕ) (s z : ℂ) :
    compLen H n (k + 1) s z = compLen H n k s (H (n + k) s z) := by
  simpa only [compLen_one] using compLen_add H n k 1 s z

/-- If every factor in the index window `[n, n + k)` maps `G` into `G`, so does `compLen H n k s`.
-/
theorem mapsTo_compLen {H : ℕ → ℂ → ℂ → ℂ} {G : Set ℂ} {s : ℂ} {n k : ℕ}
    (hG : ∀ j, n ≤ j → j < n + k → MapsTo (H j s) G G) :
    MapsTo (compLen H n k s) G G := by
  induction k generalizing n with
  | zero =>
    intro z hz
    simpa using hz
  | succ k ih =>
    intro z hz
    rw [compLen_succ]
    refine hG n le_rfl (by omega) ?_
    refine ih (fun j hnj hjn => hG j (by omega) (by omega)) hz

/-- Joint holomorphy of `compLen H n k` on `S ×ˢ G` when each factor in `[n, n + k)` is
holomorphic on `S ×ˢ G` and maps `S ×ˢ G` into `G`. -/
theorem differentiableOn_compLen {H : ℕ → ℂ → ℂ → ℂ} {S G : Set ℂ} {n k : ℕ}
    (hdiff : ∀ j, n ≤ j → j < n + k →
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    (hmaps : ∀ j, n ≤ j → j < n + k →
      MapsTo (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S ×ˢ G) G) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ compLen H n k p.1 p.2) (S ×ˢ G) := by
  induction k generalizing n with
  | zero =>
    simpa [compLen_zero] using differentiableOn_snd
  | succ k ih =>
    have hinner : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ compLen H (n + 1) k p.1 p.2) (S ×ˢ G) :=
      ih (fun j hnj hjn => hdiff j (by omega) (by omega))
        (fun j hnj hjn => hmaps j (by omega) (by omega))
    have hpair : DifferentiableOn ℂ
        (fun p : ℂ × ℂ ↦ (p.1, compLen H (n + 1) k p.1 p.2)) (S ×ˢ G) :=
      differentiableOn_fst.prodMk hinner
    have hmpair : MapsTo (fun p : ℂ × ℂ ↦ (p.1, compLen H (n + 1) k p.1 p.2))
        (S ×ˢ G) (S ×ˢ G) := by
      rintro ⟨s, z⟩ ⟨hs, hz⟩
      refine ⟨hs, mapsTo_compLen (fun j hnj hjn w hw => ?_) hz⟩
      exact hmaps j (by omega) (by omega) (mk_mem_prod hs hw)
    exact (hdiff n le_rfl (by omega)).comp hpair hmpair

/-! ### Tail closeness bounds -/

/-- Closed-ball tail invariance and bound for `compLen`: if `‖H j s z - A‖ ≤ r` for all `j ≥ n`,
`s ∈ S`, and `z ∈ N ∪ closedBall A r`, then `‖compLen H n k s z - A‖ ≤ r` for every `k ≥ 1`. -/
theorem norm_compLen_sub_le {H : ℕ → ℂ → ℂ → ℂ} {S N : Set ℂ} {A : ℂ} {r : ℝ} {n : ℕ}
    (hbound : ∀ j ≥ n, ∀ s ∈ S, ∀ z ∈ N ∪ closedBall A r, ‖H j s z - A‖ ≤ r)
    {k : ℕ} (hk : 1 ≤ k) {s z : ℂ} (hs : s ∈ S) (hz : z ∈ N ∪ closedBall A r) :
    ‖compLen H n k s z - A‖ ≤ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
  clear hk
  induction m generalizing n z with
  | zero =>
    simpa using hbound n le_rfl s hs z hz
  | succ m ih =>
    rw [compLen_succ]
    have htail : compLen H (n + 1) (m + 1) s z ∈ closedBall A r := by
      rw [mem_closedBall, dist_eq_norm]
      exact ih (fun j hj => hbound j (by omega)) hz
    exact hbound n le_rfl s hs _ (Or.inr htail)

/-- Strict tail bound for `compLen`: if `‖H j s z - A‖ < ε` for all `j ≥ n`, `s ∈ S`, and
`z ∈ N ∪ closedBall A ε`, then `‖compLen H n k s z - A‖ < ε` for every `k ≥ 1`. -/
theorem norm_compLen_sub_lt {H : ℕ → ℂ → ℂ → ℂ} {S N : Set ℂ} {A : ℂ} {ε : ℝ} {n : ℕ}
    (hbound : ∀ j ≥ n, ∀ s ∈ S, ∀ z ∈ N ∪ closedBall A ε, ‖H j s z - A‖ < ε)
    {k : ℕ} (hk : 1 ≤ k) {s z : ℂ} (hs : s ∈ S) (hz : z ∈ N ∪ closedBall A ε) :
    ‖compLen H n k s z - A‖ < ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
  clear hk
  induction m generalizing n z with
  | zero =>
    simpa using hbound n le_rfl s hs z hz
  | succ m ih =>
    rw [compLen_succ]
    have htail : compLen H (n + 1) (m + 1) s z ∈ closedBall A ε := by
      rw [mem_closedBall, dist_eq_norm]
      exact (ih (fun j hj => hbound j (by omega)) hz).le
    exact hbound n le_rfl s hs _ (Or.inr htail)

/-! ### Supremum-norm summability equivalence -/

/-- Equivalence between the supremum-norm series assumption (`BddAbove` + `Summable` of `sSup`)
and the existence of a summable real majorant `c` bounding `‖H j s z - A‖` uniformly on
`S ×ˢ N` for all `j ≥ 1`. -/
theorem summable_sSup_iff_exists_summable_bound {H : ℕ → ℂ → ℂ → ℂ} {S N : Set ℂ} {A : ℂ}
    (hS : S.Nonempty) (hN : N.Nonempty) :
    ((∀ j ≥ 1, BddAbove {r : ℝ | ∃ s ∈ S, ∃ z ∈ N, ‖H j s z - A‖ = r}) ∧
      Summable (fun j : ℕ ↦
        if 1 ≤ j then sSup {r : ℝ | ∃ s ∈ S, ∃ z ∈ N, ‖H j s z - A‖ = r} else 0)) ↔
    ∃ c : ℕ → ℝ, Summable c ∧ ∀ j ≥ 1, ∀ s ∈ S, ∀ z ∈ N, ‖H j s z - A‖ ≤ c j := by
  constructor
  · rintro ⟨hbdd, hsum⟩
    refine ⟨fun j ↦ if 1 ≤ j then sSup {r : ℝ | ∃ s ∈ S, ∃ z ∈ N, ‖H j s z - A‖ = r} else 0,
      hsum, ?_⟩
    intro j hj s hs z hz
    dsimp only
    rw [ite_eq_left hj]
    exact le_csSup (hbdd j hj) ⟨s, hs, z, hz, rfl⟩
  · rintro ⟨c, hc, hbound⟩
    have hbdd : ∀ j ≥ 1, BddAbove {r : ℝ | ∃ s ∈ S, ∃ z ∈ N, ‖H j s z - A‖ = r} := by
      intro j hj
      refine ⟨c j, ?_⟩
      rintro r ⟨s, hs, z, hz, rfl⟩
      exact hbound j hj s hs z hz
    refine ⟨hbdd, ?_⟩
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) ((summable_nat_add_iff 1).mpr hc)
    · have hj : 1 ≤ j + 1 := by omega
      rw [ite_eq_left hj]
      obtain ⟨s₀, hs₀⟩ := hS
      obtain ⟨z₀, hz₀⟩ := hN
      exact (norm_nonneg _).trans (le_csSup (hbdd (j + 1) hj) ⟨s₀, hs₀, z₀, hz₀, rfl⟩)
    · have hj : 1 ≤ j + 1 := by omega
      rw [ite_eq_left hj]
      obtain ⟨s₀, hs₀⟩ := hS
      obtain ⟨z₀, hz₀⟩ := hN
      exact csSup_le ⟨_, s₀, hs₀, z₀, hz₀, rfl⟩ fun r ⟨s, hs, z, hz, hr⟩ =>
        hr ▸ hbound (j + 1) hj s hs z hz

/-! ### Contraction estimate and uniform tail convergence -/

/-- Helper lemma: a tail starting at `N₀` whose factors map `S ×ˢ closedBall A (2 * δ)` into
`closedBall A (δ / 4)` with a summable majorant `c` satisfies the Lipschitz contraction estimate,
converges uniformly on `S ×ˢ (N ∪ closedBall A (2 * δ))` to a holomorphic function `F : ℂ → ℂ`
with `F s ∈ closedBall A (δ / 4)` for all `s ∈ S`. -/
private theorem tail_uniform_convergence {S G N : Set ℂ} (hS : IsOpen S)
    {A : ℂ} {δ : ℝ} (hδ : 0 < δ) (hball : closedBall A (2 * δ) ⊆ G)
    {H : ℕ → ℂ → ℂ → ℂ} {N₀ : ℕ}
    (hdiff : ∀ j ≥ N₀, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    (hmaps : ∀ j ≥ N₀, ∀ s ∈ S, ∀ z ∈ G, H j s z ∈ G)
    {c : ℕ → ℝ} (hc : Summable c)
    (hbound : ∀ j ≥ N₀, ∀ s ∈ S, ∀ z ∈ N ∪ closedBall A (2 * δ), ‖H j s z - A‖ ≤ c j)
    (hsmall : ∀ j ≥ N₀, c j ≤ δ / 4) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F S ∧ (∀ s ∈ S, F s ∈ closedBall A (δ / 4)) ∧
      TendstoUniformlyOn (fun m (p : ℂ × ℂ) ↦ compLen H N₀ m p.1 p.2)
        (fun p ↦ F p.1) atTop (S ×ˢ (N ∪ closedBall A (2 * δ))) := by
  classical
  have h14 : closedBall A (δ / 4) ⊆ closedBall A δ :=
    closedBall_subset_closedBall (by linarith)
  have h12 : closedBall A δ ⊆ closedBall A (2 * δ) :=
    closedBall_subset_closedBall (by linarith)
  -- Step 1: Bound `compLen H j m s z` inside `closedBall A (δ / 4)` for `m ≥ 1` and `j ≥ N₀`.
  have hcomp_small : ∀ m ≥ 1, ∀ j ≥ N₀, ∀ s ∈ S, ∀ z ∈ N ∪ closedBall A (2 * δ),
      ‖compLen H j m s z - A‖ ≤ δ / 4 := by
    intro m hm j hj s hs z hz
    refine norm_compLen_sub_le (N := N ∪ closedBall A (2 * δ)) ?_ hm hs (Or.inl hz)
    intro l hl s' hs' z' hz'
    have hle : l ≥ N₀ := hj.trans hl
    rcases hz' with (hzN | hzb) | hzb2
    · exact (hbound l hle s' hs' z' (Or.inl hzN)).trans (hsmall l hle)
    · exact (hbound l hle s' hs' z' (Or.inr hzb)).trans (hsmall l hle)
    · have hzb_big : z' ∈ closedBall A (2 * δ) := closedBall_subset_closedBall (by linarith) hzb2
      exact (hbound l hle s' hs' z' (Or.inr hzb_big)).trans (hsmall l hle)
  -- Step 2: Schwarz lemma derivative bound `‖deriv (compLen H N₀ m s) z‖ ≤ 2 / 3` for `m ≥ 1`.
  have hderiv_bound : ∀ m ≥ 1, ∀ s ∈ S, ∀ z ∈ closedBall A δ,
      ‖deriv (fun w ↦ compLen H N₀ m s w) z‖ ≤ (2 : ℝ) / 3 := by
    intro m hm s hs z hz
    have hsub_ball : ball z (3 * δ / 4) ⊆ closedBall A (2 * δ) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hw
      rw [mem_closedBall, dist_eq_norm] at hz
      calc ‖w - A‖ = ‖(w - z) + (z - A)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - A‖ := norm_add_le _ _
        _ ≤ 3 * δ / 4 + δ := by linarith
        _ ≤ 2 * δ := by linarith
    have hdiff_s : DifferentiableOn ℂ (fun w ↦ compLen H N₀ m s w) (ball z (3 * δ / 4)) := by
      have hjoint : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ compLen H N₀ m p.1 p.2) (S ×ˢ G) :=
        differentiableOn_compLen (fun j hj _ => hdiff j hj)
          (fun j hj _ p hp => hmaps j hj p.1 hp.1 p.2 hp.2)
      exact hjoint.comp (differentiableOn_const s |>.prodMk differentiableOn_id)
        (fun u hu => ⟨hs, hball (hsub_ball hu)⟩)
    have hmaps_s : MapsTo (fun w ↦ compLen H N₀ m s w) (ball z (3 * δ / 4))
        (closedBall (compLen H N₀ m s z) (δ / 2)) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      have hw_val := hcomp_small m hm N₀ le_rfl s hs w (Or.inr (hsub_ball hw))
      have hz_val := hcomp_small m hm N₀ le_rfl s hs z (Or.inr (h12 hz))
      calc ‖compLen H N₀ m s w - compLen H N₀ m s z‖
          = ‖(compLen H N₀ m s w - A) - (compLen H N₀ m s z - A)‖ := by ring_nf
        _ ≤ ‖compLen H N₀ m s w - A‖ + ‖compLen H N₀ m s z - A‖ := norm_sub_le _ _
        _ ≤ δ / 4 + δ / 4 := add_le_add hw_val hz_val
        _ = δ / 2 := by ring
    have hsch := Complex.norm_deriv_le_div_of_mapsTo_ball hdiff_s hmaps_s
      (by positivity : 0 < 3 * δ / 4)
    refine hsch.trans_eq ?_
    field_simp
    norm_num
  -- Step 3: Lipschitz bound on `closedBall A δ` for `m ≥ 1`.
  have hlip : ∀ m ≥ 1, ∀ s ∈ S, ∀ z₁ ∈ closedBall A δ, ∀ z₂ ∈ closedBall A δ,
      ‖compLen H N₀ m s z₁ - compLen H N₀ m s z₂‖ ≤ ((2 : ℝ) / 3) * ‖z₁ - z₂‖ := by
    intro m hm s hs z₁ hz₁ z₂ hz₂
    have hdiff_s : DifferentiableOn ℂ (fun w ↦ compLen H N₀ m s w) (ball A (3 * δ / 2)) := by
      have hjoint : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ compLen H N₀ m p.1 p.2) (S ×ˢ G) :=
        differentiableOn_compLen (fun j hj _ => hdiff j hj)
          (fun j hj _ p hp => hmaps j hj p.1 hp.1 p.2 hp.2)
      refine hjoint.comp (differentiableOn_const s |>.prodMk differentiableOn_id)
        (fun u hu => ⟨hs, hball ?_⟩)
      exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hu)
    have hdat : ∀ z ∈ closedBall A δ, DifferentiableAt ℂ (fun w ↦ compLen H N₀ m s w) z := by
      intro z hz
      exact hdiff_s.differentiableAt (isOpen_ball.mem_nhds (by
        rw [mem_ball, dist_eq_norm]
        rw [mem_closedBall, dist_eq_norm] at hz
        linarith))
    exact (convex_closedBall A δ).norm_image_sub_le_of_norm_deriv_le hdat
      (hderiv_bound m hm s hs) hz₂ hz₁
  -- Step 4: Consecutive differences at `z = A`:
  -- `‖compLen H N₀ (m + 1) s A - compLen H N₀ m s A‖ ≤ (2 / 3) * c (N₀ + m)` for `m ≥ 1`.
  have hstep_A : ∀ m ≥ 1, ∀ s ∈ S,
      ‖compLen H N₀ (m + 1) s A - compLen H N₀ m s A‖ ≤ ((2 : ℝ) / 3) * c (N₀ + m) := by
    intro m hm s hs
    rw [compLen_succ_right]
    have hA : A ∈ closedBall A δ := mem_closedBall_self hδ.le
    have hHA : H (N₀ + m) s A ∈ closedBall A δ := by
      apply h14
      rw [mem_closedBall, dist_eq_norm]
      have h1 := hbound (N₀ + m) (by omega) s hs A (Or.inr (mem_closedBall_self (by linarith)))
      exact h1.trans (hsmall (N₀ + m) (by omega))
    have hlip_app := hlip m hm s hs (H (N₀ + m) s A) hHA A hA
    refine hlip_app.trans ?_
    exact mul_le_mul_of_nonneg_left
      (hbound (N₀ + m) (by omega) s hs A (Or.inr (mem_closedBall_self (by linarith))))
      (by norm_num)
  -- Step 5: `m ↦ compLen H N₀ m s A` is uniformly Cauchy on `S`, hence converges uniformly on `S`
  -- to a holomorphic function `F : ℂ → ℂ` with `F s ∈ closedBall A (δ / 4)`.
  have hc_tail : Summable (fun m : ℕ ↦ ((2 : ℝ) / 3) * c (N₀ + m)) := by
    have h1 : Summable (fun m : ℕ ↦ ((2 : ℝ) / 3) * c (m + N₀)) :=
      (hc.comp_injective (add_left_injective N₀)).mul_left ((2 : ℝ) / 3)
    simpa only [add_comm] using h1
  have hcauchy_A : UniformCauchySeqOn (fun m s ↦ compLen H N₀ m s A) atTop S := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := (summable_iff_vanishing_norm.mp hc_tail) (ε / 2) (half_pos hε)
    refine ⟨max 1 (M₀.sup id + 1), fun m hm n hn s hs => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm]
    have hle_sum : ‖compLen H N₀ m s A - compLen H N₀ n s A‖ ≤
        ∑ k ∈ Finset.Ico m n, ‖compLen H N₀ (k + 1) s A - compLen H N₀ k s A‖ := by
      have hdist := dist_le_Ico_sum_dist (fun k ↦ compLen H N₀ k s A) hmn
      rw [dist_eq_norm] at hdist
      refine hdist.trans_eq ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dist_eq_norm, norm_sub_rev]
    have hsum_bound :
        ∑ k ∈ Finset.Ico m n, ‖compLen H N₀ (k + 1) s A - compLen H N₀ k s A‖ ≤
          ∑ k ∈ Finset.Ico m n, ((2 : ℝ) / 3) * c (N₀ + k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (le_max_left 1 (M₀.sup id + 1)).trans (hm.trans (Finset.mem_Ico.mp hk).1)
      exact hstep_A k hk1 s hs
    have hdisj : Disjoint (Finset.Ico m n) M₀ := by
      rw [Finset.disjoint_left]
      intro k hk hkM
      have h1 : M₀.sup id + 1 ≤ k :=
        (le_max_right 1 (M₀.sup id + 1)).trans (hm.trans (Finset.mem_Ico.mp hk).1)
      have h2 : k ≤ M₀.sup id := Finset.le_sup (f := id) hkM
      omega
    have hvan := hM₀ (Finset.Ico m n) hdisj
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Ico m n, ((2 : ℝ) / 3) * c (N₀ + k) := by
      refine Finset.sum_nonneg fun k hk => ?_
      have hk1 : 1 ≤ k := (le_max_left 1 (M₀.sup id + 1)).trans (hm.trans (Finset.mem_Ico.mp hk).1)
      exact le_trans (norm_nonneg _) (hstep_A k hk1 s hs)
    rw [Real.norm_eq_abs, abs_of_nonneg hsum_nonneg] at hvan
    exact lt_of_le_of_lt (hle_sum.trans hsum_bound) (lt_trans hvan (half_lt_self hε))
  -- Define pointwise limit `F` on `ℂ` via `limUnder` (on `S`, sequences are Cauchy).
  let F : ℂ → ℂ := fun s ↦ limUnder atTop (fun m ↦ compLen H N₀ m s A)
  have htend_pt : ∀ s ∈ S, Tendsto (fun m ↦ compLen H N₀ m s A) atTop (𝓝 (F s)) := fun s hs =>
    (hcauchy_A.cauchySeq hs).tendsto_limUnder
  have htend_unif_A : TendstoUniformlyOn (fun m s ↦ compLen H N₀ m s A) F atTop S :=
    hcauchy_A.tendstoUniformlyOn_of_tendsto htend_pt
  have hF_diff : DifferentiableOn ℂ F S := by
    refine htend_unif_A.tendstoLocallyUniformlyOn.differentiableOn ?_ hS
    refine Eventually.of_forall fun m => ?_
    have hjoint : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ compLen H N₀ m p.1 p.2) (S ×ˢ G) :=
      differentiableOn_compLen (fun j hj _ => hdiff j hj)
        (fun j hj _ p hp => hmaps j hj p.1 hp.1 p.2 hp.2)
    exact hjoint.comp (differentiableOn_id.prodMk (differentiableOn_const A))
      (fun s hs => ⟨hs, hball (mem_closedBall_self (by linarith))⟩)
  have hF_ball : ∀ s ∈ S, F s ∈ closedBall A (δ / 4) := by
    intro s hs
    refine isClosed_closedBall.mem_of_tendsto (htend_pt s hs) ?_
    rw [eventually_atTop]
    refine ⟨1, fun m hm => ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hcomp_small m hm N₀ le_rfl s hs A (Or.inr (mem_closedBall_self (by linarith)))
  -- Step 6: Uniform convergence on `S ×ˢ (N ∪ closedBall A (2 * δ))`.
  refine ⟨F, hF_diff, hF_ball, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at htend_unif_A ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (htend_unif_A (ε / 2) (half_pos hε))
  have hc_zero : Tendsto c atTop (𝓝 0) := hc.tendsto_atTop_zero
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
    (hc_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (3 / 4) * ε)))
  let M₁ : ℕ := max (max 1 K₁) K₂
  have hM₁_pos : 1 ≤ M₁ := le_trans (le_max_left 1 K₁) (le_max_left _ K₂)
  have hM₁_K₁ : K₁ ≤ M₁ := le_trans (le_max_right 1 K₁) (le_max_left _ K₂)
  have hM₁_K₂ : K₂ ≤ M₁ := le_max_right _ K₂
  refine eventually_atTop.mpr ⟨M₁ + 1, fun m hm p hp => ?_⟩
  rcases hp with ⟨hs, hz⟩
  have hm_eq : m = M₁ + (m - M₁) := by omega
  have hm2 : 1 ≤ m - M₁ := by omega
  rw [hm_eq, compLen_add]
  let w : ℂ := compLen H (N₀ + M₁) (m - M₁) p.1 p.2
  have hw_c : ‖w - A‖ ≤ c (N₀ + M₁) := by
    dsimp only [w]
    rcases Nat.eq_or_lt_of_le hm2 with h1 | hgt
    · rw [← h1, compLen_one]
      exact hbound (N₀ + M₁) (by omega) p.1 hs p.2 hz
    · have hm2_sub : 1 ≤ (m - M₁) - 1 := by omega
      have hsucc : m - M₁ = ((m - M₁) - 1) + 1 := by omega
      rw [hsucc, compLen_succ]
      have hinner : compLen H (N₀ + M₁ + 1) ((m - M₁) - 1) p.1 p.2 ∈ closedBall A (2 * δ) := by
        refine h12 (h14 ?_)
        rw [mem_closedBall, dist_eq_norm]
        exact hcomp_small ((m - M₁) - 1) hm2_sub (N₀ + M₁ + 1) (by omega) p.1 hs p.2 hz
      exact hbound (N₀ + M₁) (by omega) p.1 hs _ (Or.inr hinner)
  have hw_ball : w ∈ closedBall A δ := by
    apply h14
    rw [mem_closedBall, dist_eq_norm]
    exact hw_c.trans (hsmall (N₀ + M₁) (by omega))
  have hdiff1 : ‖F p.1 - compLen H N₀ M₁ p.1 A‖ < ε / 2 := by
    simpa [dist_eq_norm] using hK₁ M₁ hM₁_K₁ p.1 hs
  have hdiff2 : ‖compLen H N₀ M₁ p.1 A - compLen H N₀ M₁ p.1 w‖ < ε / 2 := by
    have hlip_app := hlip M₁ hM₁_pos p.1 hs A (mem_closedBall_self hδ.le) w hw_ball
    rw [norm_sub_rev A w] at hlip_app
    have hc_small : c (N₀ + M₁) < (3 / 4) * ε := hK₂ (N₀ + M₁) (by omega)
    calc ‖compLen H N₀ M₁ p.1 A - compLen H N₀ M₁ p.1 w‖
        ≤ (2 / 3 : ℝ) * ‖w - A‖ := hlip_app
      _ ≤ (2 / 3 : ℝ) * c (N₀ + M₁) := by gcongr
      _ < (2 / 3 : ℝ) * ((3 / 4) * ε) := by gcongr
      _ = ε / 2 := by ring
  rw [dist_eq_norm]
  calc ‖F p.1 - compLen H N₀ M₁ p.1 w‖
      = ‖(F p.1 - compLen H N₀ M₁ p.1 A) + (compLen H N₀ M₁ p.1 A - compLen H N₀ M₁ p.1 w)‖ := by
        ring_nf
    _ ≤ ‖F p.1 - compLen H N₀ M₁ p.1 A‖ + ‖compLen H N₀ M₁ p.1 A - compLen H N₀ M₁ p.1 w‖ :=
      norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff1 hdiff2
    _ = ε := add_halves ε

/-! ### Theorem 1.1 (``): Locally uniform and global uniform convergence -/

/-- **Uniform convergence under uniform smallness from index `1`**: if `H j` are jointly
holomorphic on `S ×ˢ G`, map `S ×ˢ G` into `G`, have a summable majorant `c` on
`S ×ˢ (N ∪ closedBall A (2 * δ))` with `closedBall A (2 * δ) ⊆ G` and `c j ≤ δ / 4` for all
`j ≥ 1`, then `compLen H 1 n` converges uniformly on `S ×ˢ N` to a holomorphic function `F : ℂ → ℂ`
with `F s ∈ closedBall A (δ / 4) ⊆ G`. -/
theorem thmA_uniform_of_small {S G N : Set ℂ} (hS : IsOpen S)
    {A : ℂ} {δ : ℝ} (hδ : 0 < δ) (hball : closedBall A (2 * δ) ⊆ G)
    {H : ℕ → ℂ → ℂ → ℂ}
    (hdiff : ∀ j ≥ 1, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    (hmaps : ∀ j ≥ 1, ∀ s ∈ S, ∀ z ∈ G, H j s z ∈ G)
    {c : ℕ → ℝ} (hc : Summable c)
    (hbound : ∀ j ≥ 1, ∀ s ∈ S, ∀ z ∈ N ∪ closedBall A (2 * δ), ‖H j s z - A‖ ≤ c j)
    (hsmall : ∀ j ≥ 1, c j ≤ δ / 4) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F S ∧ MapsTo F S G ∧
      TendstoUniformlyOn (fun n (p : ℂ × ℂ) ↦ compLen H 1 n p.1 p.2)
        (fun p ↦ F p.1) atTop (S ×ˢ N) := by
  obtain ⟨F, hF_diff, hF_ball, hF_tend⟩ :=
    tail_uniform_convergence hS hδ hball (N₀ := 1) hdiff hmaps hc hbound hsmall
  have hF_maps : MapsTo F S G := fun s hs =>
    hball (closedBall_subset_closedBall (by linarith) (hF_ball s hs))
  refine ⟨F, hF_diff, hF_maps, hF_tend.mono ?_⟩
  exact prod_mono_right subset_union_left

/-- **Locally uniform convergence of infinite holomorphic compositions**: Let `S, G ⊆ ℂ` be open,
`A ∈ G`, and let `H j : ℂ → ℂ → ℂ` (`j ≥ 1`) be jointly holomorphic on `S ×ˢ G` mapping `S ×ˢ G`
into `G`. Suppose that for every compact `K ⊆ S` and compact `N ⊆ G`, there is a summable majorant
`c` with `‖H j s z - A‖ ≤ c j` on `K ×ˢ N`. Then there exists a holomorphic function `F : ℂ → ℂ`
mapping `S` into `G` such that `compLen H 1 n (p.1) (p.2)` converges locally uniformly on
`S ×ˢ G` to `F p.1`. -/
theorem thmA_locallyUniform {S G : Set ℂ} (hS : IsOpen S) (hG : IsOpen G) {A : ℂ} (hA : A ∈ G)
    {H : ℕ → ℂ → ℂ → ℂ}
    (hdiff : ∀ j ≥ 1, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    (hmaps : ∀ j ≥ 1, ∀ s ∈ S, ∀ z ∈ G, H j s z ∈ G)
    (hsum : ∀ K ⊆ S, IsCompact K → ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j ≥ 1, ∀ s ∈ K, ∀ z ∈ N, ‖H j s z - A‖ ≤ c j) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F S ∧ MapsTo F S G ∧
      TendstoLocallyUniformlyOn (fun n (p : ℂ × ℂ) ↦ compLen H 1 n p.1 p.2)
        (fun p ↦ F p.1) atTop (S ×ˢ G) := by
  classical
  -- Step 1: Choose `δ > 0` with `closedBall A (2 * δ) ⊆ G`.
  obtain ⟨r, hr, hrG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds hA)
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hball : closedBall A (2 * δ) ⊆ G := by
    have h2 : 2 * δ = r := by dsimp [δ]; ring
    rwa [h2]
  have hcomp_ball : IsCompact (closedBall A (2 * δ)) := isCompact_closedBall A (2 * δ)
  let F : ℂ → ℂ := fun s ↦ limUnder atTop (fun n ↦ compLen H 1 n s A)
  have hlocal_nhds : ∀ s₀ ∈ S, ∀ z₀ ∈ G, ∃ U₁ ∈ 𝓝 s₀, ∃ U₂ ∈ 𝓝 z₀,
      DifferentiableOn ℂ F U₁ ∧ MapsTo F U₁ G ∧
      TendstoUniformlyOn (fun n (p : ℂ × ℂ) ↦ compLen H 1 n p.1 p.2)
        (fun p ↦ F p.1) atTop (U₁ ×ˢ U₂) := by
    intro s₀ hs₀ z₀ hz₀
    obtain ⟨ρ₁, hρ₁, hK₁⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hs₀)
    obtain ⟨ρ₂, hρ₂, hK₂⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds hz₀)
    let K : Set ℂ := closedBall s₀ ρ₁
    let N : Set ℂ := closedBall z₀ ρ₂
    have hK_comp : IsCompact K := isCompact_closedBall s₀ ρ₁
    have hN_comp : IsCompact (N ∪ closedBall A (2 * δ)) :=
      (isCompact_closedBall z₀ ρ₂).union hcomp_ball
    have hN_sub : N ∪ closedBall A (2 * δ) ⊆ G := union_subset hK₂ hball
    obtain ⟨c, hc, hbound⟩ := hsum K hK₁ hK_comp (N ∪ closedBall A (2 * δ)) hN_sub hN_comp
    have hc_zero : Tendsto c atTop (𝓝 0) := hc.tendsto_atTop_zero
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hc_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4)))
    let N₀ : ℕ := max 1 M₀
    have hN₀ : 1 ≤ N₀ := le_max_left 1 M₀
    have hsmall : ∀ j ≥ N₀, c j ≤ δ / 4 := fun j hj =>
      (hM₀ j ((le_max_right 1 M₀).trans hj)).le
    let U := ball s₀ ρ₁
    have hUS : U ⊆ S := ball_subset_closedBall.trans hK₁
    have hdiff_U : ∀ j ≥ N₀, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ H j p.1 p.2) (U ×ˢ G) :=
      fun j hj => (hdiff j (hN₀.trans hj)).mono (prod_mono hUS subset_rfl)
    have hmaps_U : ∀ j ≥ N₀, ∀ s ∈ U, ∀ z ∈ G, H j s z ∈ G :=
      fun j hj s hs z hz => hmaps j (hN₀.trans hj) s (hUS hs) z hz
    have hbound_U : ∀ j ≥ N₀, ∀ s ∈ U, ∀ z ∈ N ∪ closedBall A (2 * δ), ‖H j s z - A‖ ≤ c j :=
      fun j hj s hs z hz => hbound j (hN₀.trans hj) s (ball_subset_closedBall hs) z hz
    obtain ⟨F_tail, hFt_diff, hFt_ball, hFt_tend⟩ :=
      tail_uniform_convergence isOpen_ball hδ hball hdiff_U hmaps_U hc hbound_U hsmall
    -- Now compose with the prefix `compLen H 1 (N₀ - 1)` on the compact neighborhood
    -- `C_s := closedBall s₀ (ρ₁ / 2) ⊆ U` and `C_z := closedBall A (δ / 2) ⊆ G`.
    let U₁ := ball s₀ (ρ₁ / 2)
    let U₂ := ball z₀ ρ₂
    let C_s := closedBall s₀ (ρ₁ / 2)
    let C_z := closedBall A (δ / 2)
    have hCs_U : C_s ⊆ U := by
      intro s hs
      rw [mem_ball, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hs
      linarith
    have hCs_S : C_s ⊆ S := hCs_U.trans hUS
    have hCz_G : C_z ⊆ G := (closedBall_subset_closedBall (by linarith)).trans hball
    have hU₁_Cs : U₁ ⊆ C_s := ball_subset_closedBall
    have hU₂_N : U₂ ⊆ N := ball_subset_closedBall
    have hP_diff : DifferentiableOn ℂ
        (fun p : ℂ × ℂ ↦ compLen H 1 (N₀ - 1) p.1 p.2) (S ×ˢ G) :=
      differentiableOn_compLen (fun j hj _ => hdiff j hj)
        (fun j hj _ p hp => hmaps j hj p.1 hp.1 p.2 hp.2)
    have hP_unif : UniformContinuousOn
        (fun p : ℂ × ℂ ↦ compLen H 1 (N₀ - 1) p.1 p.2) (C_s ×ˢ C_z) := by
      refine (isCompact_closedBall s₀ (ρ₁ / 2) |>.prod
        (isCompact_closedBall A (δ / 2))).uniformContinuousOn_of_continuous ?_
      exact (hP_diff.mono (prod_mono hCs_S hCz_G)).continuousOn
    -- Uniform convergence of `p ↦ (p.1, compLen H N₀ m p.1 p.2)` to `p ↦ (p.1, F_tail p.1)`
    -- on `U₁ ×ˢ (N ∪ closedBall A (2 * δ))`.
    have hpair_tend : TendstoUniformlyOn
        (fun (m : ℕ) (p : ℂ × ℂ) ↦ (p.1, compLen H N₀ m p.1 p.2))
        (fun p ↦ (p.1, F_tail p.1)) atTop (U₁ ×ˢ (N ∪ closedBall A (2 * δ))) := by
      rw [Metric.tendstoUniformlyOn_iff] at hFt_tend ⊢
      intro ε hε
      filter_upwards [hFt_tend ε hε] with m hm p hp
      simpa [Prod.dist_eq, max_lt_iff, hε] using hm p ⟨hCs_U (hU₁_Cs hp.1), hp.2⟩
    -- Eventually `compLen H N₀ m p.1 p.2 ∈ C_z` on `U₁ ×ˢ (N ∪ closedBall A (2 * δ))`.
    have hmem_Cz : ∀ᶠ m in atTop, ∀ p ∈ U₁ ×ˢ (N ∪ closedBall A (2 * δ)),
        (p.1, compLen H N₀ m p.1 p.2) ∈ C_s ×ˢ C_z := by
      rw [Metric.tendstoUniformlyOn_iff] at hFt_tend
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hFt_tend (δ / 4) (by positivity))
      refine eventually_atTop.mpr ⟨M₁, fun m hm p hp => ?_⟩
      refine ⟨hU₁_Cs hp.1, ?_⟩
      have hclose : ‖F_tail p.1 - compLen H N₀ m p.1 p.2‖ < δ / 4 := by
        simpa [dist_eq_norm] using hM₁ m hm p ⟨hCs_U (hU₁_Cs hp.1), hp.2⟩
      have hFt_m : ‖F_tail p.1 - A‖ ≤ δ / 4 := by
        have := hFt_ball p.1 (hCs_U (hU₁_Cs hp.1))
        rwa [mem_closedBall, dist_eq_norm] at this
      rw [mem_closedBall, dist_eq_norm]
      calc ‖compLen H N₀ m p.1 p.2 - A‖
          = ‖(F_tail p.1 - A) - (F_tail p.1 - compLen H N₀ m p.1 p.2)‖ := by ring_nf
        _ ≤ ‖F_tail p.1 - A‖ + ‖F_tail p.1 - compLen H N₀ m p.1 p.2‖ := norm_sub_le _ _
        _ ≤ δ / 4 + δ / 4 := add_le_add hFt_m hclose.le
        _ = δ / 2 := by ring
    have hlim_Cz : ∀ p ∈ U₁ ×ˢ (N ∪ closedBall A (2 * δ)), (p.1, F_tail p.1) ∈ C_s ×ˢ C_z := by
      intro p hp
      refine ⟨hU₁_Cs hp.1, ?_⟩
      exact closedBall_subset_closedBall (by linarith) (hFt_ball p.1 (hCs_U (hU₁_Cs hp.1)))
    have hcomp_tend : TendstoUniformlyOn
        (fun m (p : ℂ × ℂ) ↦ compLen H 1 (N₀ - 1) p.1 (compLen H N₀ m p.1 p.2))
        (fun p ↦ compLen H 1 (N₀ - 1) p.1 (F_tail p.1)) atTop
        (U₁ ×ˢ (N ∪ closedBall A (2 * δ))) :=
      hP_unif.comp_tendstoUniformlyOn_eventually hmem_Cz hlim_Cz hpair_tend
    -- Shift index `n = (N₀ - 1) + m` using `compLen_add` (note `1 + (N₀ - 1) = N₀`).
    have hshift_tend : TendstoUniformlyOn
        (fun n (p : ℂ × ℂ) ↦ compLen H 1 n p.1 p.2)
        (fun p ↦ compLen H 1 (N₀ - 1) p.1 (F_tail p.1)) atTop
        (U₁ ×ˢ (N ∪ closedBall A (2 * δ))) := by
      rw [Metric.tendstoUniformlyOn_iff] at hcomp_tend ⊢
      intro ε hε
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hcomp_tend ε hε)
      refine eventually_atTop.mpr ⟨M₁ + (N₀ - 1), fun n hn p hp => ?_⟩
      have hsplit : n = (N₀ - 1) + (n - (N₀ - 1)) := by omega
      have hidx : 1 + (N₀ - 1) = N₀ := by omega
      rw [hsplit, compLen_add, hidx]
      exact hM₁ (n - (N₀ - 1)) (by omega) p hp
    -- Identify `F s = compLen H 1 (N₀ - 1) s (F_tail s)` for `s ∈ U₁`.
    have hF_eq : ∀ s ∈ U₁, F s = compLen H 1 (N₀ - 1) s (F_tail s) := by
      intro s hs
      have hpt := hshift_tend.tendsto_at
        (x := (s, A)) ⟨hs, Or.inr (mem_closedBall_self (by linarith))⟩
      simpa [F] using hpt.limUnder_eq
    refine ⟨U₁, ball_mem_nhds s₀ (by positivity), U₂, ball_mem_nhds z₀ hρ₂, ?_, ?_, ?_⟩
    · refine DifferentiableOn.congr ?_ (fun s hs => hF_eq s hs)
      have hU₁_S : U₁ ⊆ S := hU₁_Cs.trans hCs_S
      have hFt_U₁ : DifferentiableOn ℂ F_tail U₁ := hFt_diff.mono (hU₁_Cs.trans hCs_U)
      refine hP_diff.comp (differentiableOn_id.prodMk hFt_U₁) fun s hs => ⟨hU₁_S hs, ?_⟩
      exact hball (closedBall_subset_closedBall (by linarith) (hFt_ball s (hCs_U (hU₁_Cs hs))))
    · intro s hs
      rw [hF_eq s hs]
      refine mapsTo_compLen (fun j hj _ z hz => ?_) ?_
      · exact hmaps j hj s (hCs_S (hU₁_Cs hs)) z hz
      · exact hball (closedBall_subset_closedBall (by linarith) (hFt_ball s (hCs_U (hU₁_Cs hs))))
    · refine (hshift_tend.mono
        (prod_mono subset_rfl (hU₂_N.trans subset_union_left))).congr_right ?_
      rintro ⟨s, z⟩ ⟨hs, _⟩
      exact (hF_eq s hs).symm
  -- Step 3: Assemble global holomorphy, `MapsTo F S G`, and `TendstoLocallyUniformlyOn`.
  have hF_diff : DifferentiableOn ℂ F S := by
    intro s₀ hs₀
    obtain ⟨U₁, hU₁, _, _, hdiff₁, -, -⟩ := hlocal_nhds s₀ hs₀ A hA
    exact (hdiff₁.differentiableAt hU₁).differentiableWithinAt
  have hF_maps : MapsTo F S G := by
    intro s₀ hs₀
    obtain ⟨U₁, hU₁, _, _, _, hmaps₁, -⟩ := hlocal_nhds s₀ hs₀ A hA
    exact hmaps₁ (mem_of_mem_nhds hU₁)
  have h_loc : TendstoLocallyUniformlyOn (fun n (p : ℂ × ℂ) ↦ compLen H 1 n p.1 p.2)
      (fun p ↦ F p.1) atTop (S ×ˢ G) := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds ?_
    rintro ⟨s₀, z₀⟩ ⟨hs₀, hz₀⟩
    obtain ⟨U₁, hU₁, U₂, hU₂, _, _, htend⟩ := hlocal_nhds s₀ hs₀ z₀ hz₀
    exact ⟨U₁ ×ˢ U₂, nhdsWithin_le_nhds (prod_mem_nhds hU₁ hU₂), htend⟩
  exact ⟨F, hF_diff, hF_maps, h_loc⟩

private theorem mapsTo_compact_compLen {S G : Set ℂ} {H : ℕ → ℂ → ℂ → ℂ}
    (hmaps_compact : ∀ j ≥ 1, ∀ K ⊆ G, IsCompact K →
      ∃ K' ⊆ G, IsCompact K' ∧ ∀ s ∈ S, ∀ z ∈ K, H j s z ∈ K') :
    ∀ k j : ℕ, 1 ≤ j → ∀ K ⊆ G, IsCompact K →
      ∃ K' ⊆ G, IsCompact K' ∧ ∀ s ∈ S, ∀ z ∈ K, compLen H j k s z ∈ K' := by
  intro k
  induction k with
  | zero =>
    intro j _ K hKG hK
    exact ⟨K, hKG, hK, fun _ _ _ hz ↦ hz⟩
  | succ k ih =>
    intro j hj K hKG hK
    obtain ⟨K₁, hK₁G, hK₁_comp, hK₁_mem⟩ := ih (j + 1) (by omega) K hKG hK
    obtain ⟨K₂, hK₂G, hK₂_comp, hK₂_mem⟩ := hmaps_compact j hj K₁ hK₁G hK₁_comp
    refine ⟨K₂, hK₂G, hK₂_comp, fun s hs z hz ↦ ?_⟩
    rw [compLen_succ]
    exact hK₂_mem s hs _ (hK₁_mem s hs z hz)

private theorem uniform_equicontinuous_factor {S G : Set ℂ} {A : ℂ} (hG : IsOpen G)
    {H : ℕ → ℂ → ℂ → ℂ}
    (hdiff : ∀ j ≥ 1, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    (hsum : ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j ≥ 1, ∀ s ∈ S, ∀ z ∈ N, ‖H j s z - A‖ ≤ c j)
    {j : ℕ} (hj : 1 ≤ j) {K : Set ℂ} (hKG : K ⊆ G) (hK : IsCompact K) :
    ∀ ε > 0, ∃ η > 0, ∀ s ∈ S, ∀ w₁ ∈ K, ∀ w₂ ∈ K,
      ‖w₁ - w₂‖ < η → ‖H j s w₁ - H j s w₂‖ < ε := by
  classical
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, one_pos, fun _ _ _ hw₁ ↦ hw₁.elim⟩
  have hrad : ∀ z ∈ K, ∃ r > 0, closedBall z (2 * r) ⊆ G := by
    intro z hz
    obtain ⟨R, hR, hRG⟩ := Metric.isOpen_iff.mp hG z (hKG hz)
    refine ⟨R / 3, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith)).trans hRG
  choose! rz hrz_pos hrz_sub using hrad
  obtain ⟨I, hIK, hI_fin, hI_cov⟩ := hK.elim_finite_subcover_image (fun z _ ↦ isOpen_ball)
    (fun z hz ↦ mem_biUnion hz (mem_ball_self (hrz_pos z hz)))
  let J : Finset ℂ := hI_fin.toFinset
  have hJK : ∀ z ∈ J, z ∈ K := fun z hz ↦ hIK (hI_fin.mem_toFinset.mp hz)
  have hJ_cov : K ⊆ ⋃ z ∈ J, ball z (rz z) := by
    intro w hw
    obtain ⟨z, hzI, hwz⟩ := mem_iUnion₂.mp (hI_cov hw)
    exact mem_iUnion₂.mpr ⟨z, hI_fin.mem_toFinset.mpr hzI, hwz⟩
  have hJ_ne : J.Nonempty := by
    by_contra hJ_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hJ_empty
    obtain ⟨z, hz⟩ := hK_ne
    have hmem := hJ_cov hz
    simp [hJ_empty] at hmem
  let r₀ : ℝ := J.inf' hJ_ne rz
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hJ_ne).mpr fun z hz ↦ hrz_pos z (hJK z hz)
  let Kplus : Set ℂ := ⋃ z ∈ J, closedBall z (2 * rz z)
  have hKp_sub : Kplus ⊆ G := iUnion₂_subset fun z hz ↦ hrz_sub z (hJK z hz)
  have hKp_comp : IsCompact Kplus :=
    J.isCompact_biUnion fun z _ ↦ isCompact_closedBall z (2 * rz z)
  obtain ⟨c, _, hc_bd⟩ := hsum Kplus hKp_sub hKp_comp
  let M : ℝ := max 0 (c j)
  have hM_nonneg : 0 ≤ M := le_max_left 0 (c j)
  let L : ℝ := 4 * M / r₀ + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨min (r₀ / 2) (ε / L), lt_min (by positivity) (div_pos hε hL_pos), ?_⟩
  intro s hs w₁ hw₁ w₂ hw₂ hdist
  obtain ⟨z, hzJ, hw₂_ball⟩ := mem_iUnion₂.mp (hJ_cov hw₂)
  have hr₀_le : r₀ ≤ rz z := Finset.inf'_le rz hzJ
  have hball_sub : ∀ t ∈ closedBall w₂ (r₀ / 2), ball t (r₀ / 2) ⊆ Kplus := by
    intro t ht u hu
    refine mem_iUnion₂.mpr ⟨z, hzJ, ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hu hw₂_ball
    rw [mem_closedBall, dist_eq_norm] at ht
    calc
      ‖u - z‖ = ‖(u - t) + (t - w₂) + (w₂ - z)‖ := by ring_nf
      _ ≤ ‖u - t‖ + ‖t - w₂‖ + ‖w₂ - z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ r₀ / 2 + r₀ / 2 + rz z := by linarith
      _ ≤ 2 * rz z := by linarith
  have hderiv_bd : ∀ t ∈ closedBall w₂ (r₀ / 2), ‖deriv (fun u ↦ H j s u) t‖ ≤ 4 * M / r₀ := by
    intro t ht
    have hsub_G : ball t (r₀ / 2) ⊆ G := (hball_sub t ht).trans hKp_sub
    have hdiff_t : DifferentiableOn ℂ (fun u ↦ H j s u) (ball t (r₀ / 2)) :=
      (hdiff j hj).comp (differentiableOn_const s |>.prodMk differentiableOn_id)
        fun u hu ↦ ⟨hs, hsub_G hu⟩
    have hmaps_t :
        MapsTo (fun u ↦ H j s u) (ball t (r₀ / 2)) (closedBall (H j s t) (2 * M)) := by
      intro u hu
      rw [mem_closedBall, dist_eq_norm]
      have hu_Kp : u ∈ Kplus := hball_sub t ht hu
      have ht_Kp : t ∈ Kplus := hball_sub t ht (mem_ball_self (by positivity))
      have hu_bd : ‖H j s u - A‖ ≤ M := (hc_bd j hj s hs u hu_Kp).trans (le_max_right _ _)
      have ht_bd : ‖H j s t - A‖ ≤ M := (hc_bd j hj s hs t ht_Kp).trans (le_max_right _ _)
      calc
        ‖H j s u - H j s t‖ = ‖(H j s u - A) - (H j s t - A)‖ := by ring_nf
        _ ≤ ‖H j s u - A‖ + ‖H j s t - A‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add hu_bd ht_bd
        _ = 2 * M := by ring
    have hsch := Complex.norm_deriv_le_div_of_mapsTo_ball hdiff_t hmaps_t
      (by positivity : 0 < r₀ / 2)
    refine hsch.trans_eq ?_
    field_simp
    ring
  have hw₁_ball : w₁ ∈ closedBall w₂ (r₀ / 2) := by
    rw [mem_closedBall, dist_eq_norm]
    exact (hdist.trans_le (min_le_left _ _)).le
  have hdat : ∀ t ∈ closedBall w₂ (r₀ / 2), DifferentiableAt ℂ (fun u ↦ H j s u) t := by
    intro t ht
    have hsub_G : ball t (r₀ / 2) ⊆ G := (hball_sub t ht).trans hKp_sub
    have hdiff_t : DifferentiableOn ℂ (fun u ↦ H j s u) (ball t (r₀ / 2)) :=
      (hdiff j hj).comp (differentiableOn_const s |>.prodMk differentiableOn_id)
        fun u hu ↦ ⟨hs, hsub_G hu⟩
    exact hdiff_t.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  have hlip := (convex_closedBall w₂ (r₀ / 2)).norm_image_sub_le_of_norm_deriv_le hdat hderiv_bd
    (mem_closedBall_self (by positivity)) hw₁_ball
  have hlt : ‖w₁ - w₂‖ < ε / L := hdist.trans_le (min_le_right _ _)
  calc
    ‖H j s w₁ - H j s w₂‖ ≤ (4 * M / r₀) * ‖w₁ - w₂‖ := hlip
    _ ≤ L * ‖w₁ - w₂‖ := by gcongr; linarith
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hlt hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private theorem uniform_equicontinuous_compLen {S G : Set ℂ} {A : ℂ} (hG : IsOpen G)
    {H : ℕ → ℂ → ℂ → ℂ}
    (hdiff : ∀ j ≥ 1, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    (hmaps_compact : ∀ j ≥ 1, ∀ K ⊆ G, IsCompact K →
      ∃ K' ⊆ G, IsCompact K' ∧ ∀ s ∈ S, ∀ z ∈ K, H j s z ∈ K')
    (hsum : ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j ≥ 1, ∀ s ∈ S, ∀ z ∈ N, ‖H j s z - A‖ ≤ c j) :
    ∀ k j : ℕ, 1 ≤ j → ∀ K ⊆ G, IsCompact K →
      ∀ ε > 0, ∃ η > 0, ∀ s ∈ S, ∀ w₁ ∈ K, ∀ w₂ ∈ K,
        ‖w₁ - w₂‖ < η → ‖compLen H j k s w₁ - compLen H j k s w₂‖ < ε := by
  intro k
  induction k with
  | zero =>
    intro j _ K _ _ ε hε
    exact ⟨ε, hε, fun _ _ _ _ _ _ h ↦ by simpa using h⟩
  | succ k ih =>
    intro j hj K hKG hK ε hε
    obtain ⟨K₁, hK₁G, hK₁_comp, hK₁_mem⟩ :=
      mapsTo_compact_compLen hmaps_compact k (j + 1) (by omega) K hKG hK
    obtain ⟨η₁, hη₁, hfact⟩ := uniform_equicontinuous_factor hG hdiff hsum hj hK₁G hK₁_comp ε hε
    obtain ⟨η, hη, hrec⟩ := ih (j + 1) (by omega) K hKG hK η₁ hη₁
    refine ⟨η, hη, fun s hs w₁ hw₁ w₂ hw₂ hdist ↦ ?_⟩
    rw [compLen_succ, compLen_succ]
    exact hfact s hs _ (hK₁_mem s hs w₁ hw₁) _ (hK₁_mem s hs w₂ hw₂)
      (hrec s hs w₁ hw₁ w₂ hw₂ hdist)

/-- **Global uniform convergence under compact-image stability**: if in addition every factor
`H j` maps `S ×ˢ K` into a compact `K' ⊆ G` for each compact `K ⊆ G`, then for every compact
`N ⊆ G`, `compLen H 1 n` converges uniformly on `S ×ˢ N` to `F p.1`. -/
theorem thmA_uniform_of_mapsTo_compact {S G : Set ℂ} (hS : IsOpen S) (hG : IsOpen G)
    {A : ℂ} (hA : A ∈ G) {H : ℕ → ℂ → ℂ → ℂ}
    (hdiff : ∀ j ≥ 1, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    (hmaps : ∀ j ≥ 1, ∀ s ∈ S, ∀ z ∈ G, H j s z ∈ G)
    (hmaps_compact : ∀ j ≥ 1, ∀ K ⊆ G, IsCompact K →
      ∃ K' ⊆ G, IsCompact K' ∧ ∀ s ∈ S, ∀ z ∈ K, H j s z ∈ K')
    (hsum : ∀ N ⊆ G, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j ≥ 1, ∀ s ∈ S, ∀ z ∈ N, ‖H j s z - A‖ ≤ c j) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F S ∧ MapsTo F S G ∧
      ∀ N ⊆ G, IsCompact N →
        TendstoUniformlyOn (fun n (p : ℂ × ℂ) ↦ compLen H 1 n p.1 p.2)
          (fun p ↦ F p.1) atTop (S ×ˢ N) := by
  classical
  obtain ⟨r, hr, hrG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds hA)
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hball : closedBall A (2 * δ) ⊆ G := by
    have h2 : 2 * δ = r := by dsimp [δ]; ring
    rwa [h2]
  have hcomp_ball : IsCompact (closedBall A (2 * δ)) := isCompact_closedBall A (2 * δ)
  obtain ⟨c₀, hc₀, hbound₀⟩ := hsum (closedBall A (2 * δ)) hball hcomp_ball
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hc₀.tendsto_atTop_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4)))
  let N₀ : ℕ := max 1 M₀
  have hN₀ : 1 ≤ N₀ := le_max_left 1 M₀
  have hsmall₀ : ∀ j ≥ N₀, c₀ j ≤ δ / 4 := fun j hj =>
    (hM₀ j ((le_max_right 1 M₀).trans hj)).le
  obtain ⟨F_tail, hFt_diff, hFt_ball, hFt_tend⟩ :=
    tail_uniform_convergence (N := ∅) hS hδ hball
      (fun j hj => hdiff j (hN₀.trans hj)) (fun j hj => hmaps j (hN₀.trans hj)) hc₀
      (fun j hj s hs z hz => by
        rcases hz with hz_empty | hzb
        · exact False.elim hz_empty
        · exact hbound₀ j (hN₀.trans hj) s hs z hzb)
      hsmall₀
  let F : ℂ → ℂ := fun s ↦ compLen H 1 (N₀ - 1) s (F_tail s)
  have hF_diff : DifferentiableOn ℂ F S := by
    have hP_diff : DifferentiableOn ℂ
        (fun p : ℂ × ℂ ↦ compLen H 1 (N₀ - 1) p.1 p.2) (S ×ˢ G) :=
      differentiableOn_compLen (fun j hj _ => hdiff j hj)
        (fun j hj _ p hp => hmaps j hj p.1 hp.1 p.2 hp.2)
    refine hP_diff.comp (differentiableOn_id.prodMk hFt_diff) fun s hs => ⟨hs, ?_⟩
    exact hball (closedBall_subset_closedBall (by linarith) (hFt_ball s hs))
  have hF_maps : MapsTo F S G := fun s hs =>
    mapsTo_compLen (fun j hj _ z hz => hmaps j hj s hs z hz)
      (hball (closedBall_subset_closedBall (by linarith) (hFt_ball s hs)))
  refine ⟨F, hF_diff, hF_maps, fun N hNG hN_comp => ?_⟩
  obtain ⟨c₁, hc₁, hbound₁⟩ := hsum (N ∪ closedBall A (2 * δ)) (union_subset hNG hball)
    (hN_comp.union hcomp_ball)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (hc₁.tendsto_atTop_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4)))
  let N₁ : ℕ := max N₀ M₁
  have hN₀_le_N₁ : N₀ ≤ N₁ := le_max_left N₀ M₁
  have hN₁ : 1 ≤ N₁ := hN₀.trans hN₀_le_N₁
  have hsmall₁ : ∀ j ≥ N₁, c₁ j ≤ δ / 4 := fun j hj =>
    (hM₁ j ((le_max_right N₀ M₁).trans hj)).le
  obtain ⟨F_tail', _, hFt'_ball, hFt'_tend⟩ := tail_uniform_convergence hS hδ hball
    (fun j hj => hdiff j (hN₁.trans hj)) (fun j hj => hmaps j (hN₁.trans hj)) hc₁
    (fun j hj s hs z hz => hbound₁ j (hN₁.trans hj) s hs z hz) hsmall₁
  have hF_eq : ∀ s ∈ S, F s = compLen H 1 (N₁ - 1) s (F_tail' s) := by
    intro s hs
    have htail_eq : F_tail s = compLen H N₀ (N₁ - N₀) s (F_tail' s) := by
      have h1 : Tendsto (fun m ↦ compLen H N₀ ((N₁ - N₀) + m) s A) atTop (𝓝 (F_tail s)) :=
        (hFt_tend.tendsto_at (x := (s, A))
          ⟨hs, Or.inr (mem_closedBall_self (by linarith : (0 : ℝ) ≤ 2 * δ))⟩).comp
            ((tendsto_add_atTop_nat (N₁ - N₀)).congr (fun a ↦ add_comm a (N₁ - N₀)))
      have h2_inner : Tendsto (fun m ↦ compLen H N₁ m s A) atTop (𝓝 (F_tail' s)) :=
        hFt'_tend.tendsto_at (x := (s, A)) ⟨hs, Or.inr (mem_closedBall_self (by linarith))⟩
      have hmid_cont : ContinuousAt (fun w ↦ compLen H N₀ (N₁ - N₀) s w) (F_tail' s) := by
        have hmid_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ compLen H N₀ (N₁ - N₀) p.1 p.2)
            (S ×ˢ G) :=
          differentiableOn_compLen (fun j hj _ => hdiff j (hN₀.trans hj))
            (fun j hj _ p hp => hmaps j (hN₀.trans hj) p.1 hp.1 p.2 hp.2)
        have hmid_s : DifferentiableOn ℂ (fun w ↦ compLen H N₀ (N₁ - N₀) s w) G :=
          hmid_diff.comp (differentiableOn_const s |>.prodMk differentiableOn_id)
            fun w hw => ⟨hs, hw⟩
        have hFt'_mem : F_tail' s ∈ G :=
          hball (closedBall_subset_closedBall (by linarith) (hFt'_ball s hs))
        exact (hmid_s.differentiableAt (hG.mem_nhds hFt'_mem)).continuousAt
      have h2 : Tendsto (fun m ↦ compLen H N₀ ((N₁ - N₀) + m) s A) atTop
          (𝓝 (compLen H N₀ (N₁ - N₀) s (F_tail' s))) := by
        have hfun : (fun m ↦ compLen H N₀ ((N₁ - N₀) + m) s A) =
            (fun m ↦ compLen H N₀ (N₁ - N₀) s (compLen H N₁ m s A)) := by
          funext m
          rw [compLen_add]
          have hadd : N₀ + (N₁ - N₀) = N₁ := by omega
          rw [hadd]
        rw [hfun]
        exact hmid_cont.tendsto.comp h2_inner
      exact tendsto_nhds_unique h1 h2
    dsimp only [F]
    have hidx : 1 + (N₀ - 1) = N₀ := by omega
    have hlen : (N₀ - 1) + (N₁ - N₀) = N₁ - 1 := by omega
    have hcomp := compLen_add H 1 (N₀ - 1) (N₁ - N₀) s (F_tail' s)
    rw [hidx, hlen] at hcomp
    rw [htail_eq, hcomp]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let K₀ : Set ℂ := closedBall A (δ / 2)
  have hK₀_sub : K₀ ⊆ G := (closedBall_subset_closedBall (by linarith)).trans hball
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall A (δ / 2)
  obtain ⟨η, hη, hequi⟩ := uniform_equicontinuous_compLen hG hdiff hmaps_compact hsum
    (N₁ - 1) 1 le_rfl K₀ hK₀_sub hK₀_comp ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hFt'_tend
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hFt'_tend (min η (δ / 4)) (lt_min hη (by positivity)))
  refine eventually_atTop.mpr ⟨M₂ + (N₁ - 1), fun n hn p hp => ?_⟩
  rcases hp with ⟨hs, hzN⟩
  have hsplit : n = (N₁ - 1) + (n - (N₁ - 1)) := by omega
  have hidx₁ : 1 + (N₁ - 1) = N₁ := by omega
  let m : ℕ := n - (N₁ - 1)
  have hm : M₂ ≤ m := by omega
  have hclose := hM₂ m hm p ⟨hs, Or.inl hzN⟩
  have hclose_η : ‖compLen H N₁ m p.1 p.2 - F_tail' p.1‖ < η := by
    rw [dist_eq_norm, norm_sub_rev] at hclose
    exact hclose.trans_le (min_le_left _ _)
  have hclose_δ : ‖F_tail' p.1 - compLen H N₁ m p.1 p.2‖ < δ / 4 := by
    rw [dist_eq_norm] at hclose
    exact hclose.trans_le (min_le_right _ _)
  have hFt'_mem : F_tail' p.1 ∈ K₀ :=
    closedBall_subset_closedBall (by linarith) (hFt'_ball p.1 hs)
  have hw_mem : compLen H N₁ m p.1 p.2 ∈ K₀ := by
    rw [mem_closedBall, dist_eq_norm]
    have hFt'_n : ‖F_tail' p.1 - A‖ ≤ δ / 4 := by
      have := hFt'_ball p.1 hs
      rwa [mem_closedBall, dist_eq_norm] at this
    calc
      ‖compLen H N₁ m p.1 p.2 - A‖
          = ‖(F_tail' p.1 - A) - (F_tail' p.1 - compLen H N₁ m p.1 p.2)‖ := by ring_nf
      _ ≤ ‖F_tail' p.1 - A‖ + ‖F_tail' p.1 - compLen H N₁ m p.1 p.2‖ := norm_sub_le _ _
      _ ≤ δ / 4 + δ / 4 := add_le_add hFt'_n hclose_δ.le
      _ = δ / 2 := by ring
  rw [dist_eq_norm, hF_eq p.1 hs, hsplit, compLen_add, hidx₁]
  simpa only [m] using hequi p.1 hs (F_tail' p.1) hFt'_mem (compLen H N₁ m p.1 p.2) hw_mem
    (by rw [norm_sub_rev]; exact hclose_η)

/-- **Global uniform convergence on `ℂ`**: when `G = Set.univ`, `compLen H 1 n` converges
uniformly on `S ×ˢ N` for every compact `N ⊆ ℂ` to a holomorphic function `F : ℂ → ℂ`. -/
theorem thmA_uniform_univ {S : Set ℂ} (hS : IsOpen S) {A : ℂ} {H : ℕ → ℂ → ℂ → ℂ}
    (hdiff : ∀ j ≥ 1, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S ×ˢ (univ : Set ℂ)))
    (hsum : ∀ N : Set ℂ, IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j ≥ 1, ∀ s ∈ S, ∀ z ∈ N, ‖H j s z - A‖ ≤ c j) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F S ∧
      ∀ N : Set ℂ, IsCompact N →
        TendstoUniformlyOn (fun n (p : ℂ × ℂ) ↦ compLen H 1 n p.1 p.2)
          (fun p ↦ F p.1) atTop (S ×ˢ N) := by
  have hmaps_compact : ∀ j ≥ 1, ∀ K ⊆ (univ : Set ℂ), IsCompact K →
      ∃ K' ⊆ (univ : Set ℂ), IsCompact K' ∧ ∀ s ∈ S, ∀ z ∈ K, H j s z ∈ K' := by
    intro j hj K _ hK
    obtain ⟨c, _, hbd⟩ := hsum K hK
    refine ⟨closedBall A (c j), subset_univ _, isCompact_closedBall A (c j), fun s hs z hz => ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hbd j hj s hs z hz
  obtain ⟨F, hF_diff, _, hF_tend⟩ := thmA_uniform_of_mapsTo_compact hS isOpen_univ (mem_univ A)
    hdiff (fun _ _ _ _ _ _ => mem_univ _) hmaps_compact fun N _ hN => hsum N hN
  exact ⟨F, hF_diff, fun N hN => hF_tend N (subset_univ _) hN⟩

/-- **Supremum-norm series formulation of locally uniform convergence (``)**:
for nonempty open `S, G ⊆ ℂ` and `A ∈ G`, if for every nonempty compact `N ⊆ G` the supremum
norms `sSup {r : ℝ | ∃ s ∈ S, ∃ z ∈ N, ‖H j s z - A‖ = r}` (`j ≥ 1`) are bounded above and
summable over `j`, then `compLen H 1 n` converges locally uniformly on `S ×ˢ G` to a holomorphic
map `F : ℂ → ℂ` mapping `S` into `G`. -/
theorem thmA_locallyUniform_sSup {S G : Set ℂ} (hS : IsOpen S) (hS_ne : S.Nonempty)
    (hG : IsOpen G) {A : ℂ} (hA : A ∈ G) {H : ℕ → ℂ → ℂ → ℂ}
    (hdiff : ∀ j ≥ 1, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S ×ˢ G))
    (hmaps : ∀ j ≥ 1, ∀ s ∈ S, ∀ z ∈ G, H j s z ∈ G)
    (hbdd : ∀ N ⊆ G, IsCompact N → N.Nonempty →
      ∀ j ≥ 1, BddAbove {r : ℝ | ∃ s ∈ S, ∃ z ∈ N, ‖H j s z - A‖ = r})
    (hsum : ∀ N ⊆ G, IsCompact N → N.Nonempty →
      Summable (fun j : ℕ ↦
        if 1 ≤ j then sSup {r : ℝ | ∃ s ∈ S, ∃ z ∈ N, ‖H j s z - A‖ = r} else 0)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F S ∧ MapsTo F S G ∧
      TendstoLocallyUniformlyOn (fun n (p : ℂ × ℂ) ↦ compLen H 1 n p.1 p.2)
        (fun p ↦ F p.1) atTop (S ×ˢ G) := by
  refine thmA_locallyUniform hS hG hA hdiff hmaps fun K hKS _ N hNG hN ↦ ?_
  rcases N.eq_empty_or_nonempty with rfl | hN_ne
  · exact ⟨0, summable_zero, fun _ _ _ _ _ hz ↦ hz.elim⟩
  · obtain ⟨c, hc, hbd⟩ := (summable_sSup_iff_exists_summable_bound hS_ne hN_ne).mp
      ⟨hbdd N hNG hN hN_ne, hsum N hNG hN hN_ne⟩
    exact ⟨c, hc, fun j hj s hs z hz ↦ hbd j hj s (hKS hs) z hz⟩

end Papers.arxiv_2103_09292

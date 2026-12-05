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
public import Papers.arxiv_2103_09292.InfiniteComposition
public import Papers.arxiv_2103_09292.TransferEquationCore

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Inductive Infinite-Composition Sequence for Holomorphic Transfer Equations

This module formalizes the inductive infinite-composition sequence construction from Section 3
(``) and the arbitrary-order sequence setup from Section 4 (``) of James
David Nixon's preprint *Second Order Transfer Equations; and Generalizations to Arbitrary Orders*
(`arXiv:2103.09292v1`), under standard Lean axioms.

Given a horizontal strip $\mathcal{S} \subseteq \mathbb{C}$, an open domain
$\mathcal{G} \subseteq \mathbb{C}$ containing a basepoint $A \in \mathcal{G}$, and a holomorphic
map $F : \mathcal{S} \times \mathcal{G}^k \to \mathcal{G}$ satisfying uniform summability of
$\|F(s - j, z) - A\|$ on a left half-strip $\mathcal{S}_{J_0} = \{s \in \mathcal{S} :
\mathrm{Re}(s) < -J_0\}$, we construct the initial infinite-composition function $y_0(s, w)$ and
the inductive sequence $y_n(s)$ on $\mathcal{S}_J$, proving joint holomorphy, leftward decay to
$A$, range bounds inside closed balls around $A$, and the shifted functional equations.

## Main declarations

* `Papers.arxiv_2103_09292.prependFin`, `prependFin_def`, `prependFin_apply`: prepends a
  complex scalar `z` before a `(k - 1)`-tuple `w : Fin (k - 1) → ℂ` to form a `k`-tuple
  `Fin k → ℂ`.
* `Papers.arxiv_2103_09292.exists_closedBall_two_mul_subset` and left half-strip invariance
  lemmas `leftHalfStrip_isOpen`, `leftHalfStrip_sub_nat`, `leftHalfStrip_shift_window`,
  `leftHalfStrip_shift_window_one`, `leftHalfStrip_shift_window_fin`, `leftHalfStrip_nonempty`.
* `Papers.arxiv_2103_09292.iterInit`, `iterInit2`, `iterInit_differentiableOn_joint`,
  `iterInit_mapsTo`, `iterInit_eq`, `iterInit_eq_add`, `iterInit_tendsto_left`,
  `exists_iterThreshold`, `iterInit2_differentiableOn`, `iterInit2_eq_add`: initial
  infinite-composition function $y_0(s, w)$ and its $k = 2$ specialization.
* `Papers.arxiv_2103_09292.iterStep`, `iterSeq`, `iterSeq2`, `iterStep_props`,
  `iterSeq_props`, `iterSeq_eq_add`, `iterSeq_diff_le`, `iterSeq2_props`: inductive
  infinite-composition sequence $y_n(s)$ on a left half-strip $\mathcal{S}_J$.

## Source correspondence

* Nixon (`arXiv:2103.09292v1`), Section 3 (``, *Constructing a sequence*):
  construction, holomorphy, leftward decay, and functional equations for $y_0(s, w)$ and $y_n(s)$
  when $k = 2$ (`iterInit2`, `iterSeq2`, `iterInit2_differentiableOn`, `iterInit2_eq_add`,
  `iterSeq2_props`).
* Nixon (`arXiv:2103.09292v1`), Section 4 (``): arbitrary-$k$ generalization of
  $y_0$ and $y_n$ (`iterInit`, `iterStep`, `iterSeq`, `iterSeq_props`, `iterSeq_eq_add`).

## Formalization Notes

* Section 3 writes decay to $0$ assuming $A = 0 \in \mathcal{G}$; for general basepoints we center
  the infinite composition at $z = A$ under the explicit hypothesis `hA : A ∈ G`, and prove uniform
  convergence of `iterStep` on $\mathcal{S}_J \times \overline{B}(A, 2\delta)$ once the threshold
  $J \ge J_0$ ensures tail smallness (`exists_iterThreshold`, `iterStep_props`).
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2103_09292

/-! ### Finite-tuple prepending and left half-strip helpers -/

/-- Prepends `z : ℂ` before `w : Fin (k - 1) → ℂ` to form a tuple `Fin k → ℂ`. -/
@[expose] def prependFin {k : ℕ} (hk : 1 ≤ k) (z : ℂ) (w : Fin (k - 1) → ℂ) : Fin k → ℂ :=
  fun i ↦ if hi : (i : ℕ) = 0 then z else w ⟨(i : ℕ) - 1, by omega⟩

/-- Definitional equality for `prependFin`. -/
theorem prependFin_def {k : ℕ} (hk : 1 ≤ k) (z : ℂ) (w : Fin (k - 1) → ℂ) :
    prependFin hk z w =
      fun i : Fin k ↦ if hi : (i : ℕ) = 0 then z else w ⟨(i : ℕ) - 1, by omega⟩ := rfl

/-- Evaluation of `prependFin` at index `i : Fin k`. -/
@[simp, grind =]
theorem prependFin_apply {k : ℕ} (hk : 1 ≤ k) (z : ℂ) (w : Fin (k - 1) → ℂ) (i : Fin k) :
    prependFin hk z w i = if hi : (i : ℕ) = 0 then z else w ⟨(i : ℕ) - 1, by omega⟩ := rfl

/-- Prepending places `z` at index `0`. -/
theorem prependFin_zero {k : ℕ} (hk : 1 ≤ k) (z : ℂ) (w : Fin (k - 1) → ℂ) :
    prependFin hk z w ⟨0, hk⟩ = z := by simp

/-- Prepending places `w i` at index `i + 1`. -/
theorem prependFin_succ {k : ℕ} (hk : 1 ≤ k) (z : ℂ) (w : Fin (k - 1) → ℂ) (i : Fin (k - 1)) :
    prependFin hk z w ⟨(i : ℕ) + 1, by omega⟩ = w i := by simp

/-- Coordinate membership for `prependFin`. -/
theorem prependFin_mem {k : ℕ} (hk : 1 ≤ k) {U : Set ℂ} {z : ℂ} {w : Fin (k - 1) → ℂ}
    (hz : z ∈ U) (hw : ∀ i, w i ∈ U) (i : Fin k) : prependFin hk z w i ∈ U := by
  rw [prependFin_apply]; split_ifs
  · exact hz
  · exact hw _

/-- Joint holomorphy of `(z, w) ↦ prependFin hk z w` on `ℂ × (Fin (k - 1) → ℂ)`. -/
theorem differentiable_prependFin {k : ℕ} (hk : 1 ≤ k) :
    Differentiable ℂ (fun p : ℂ × (Fin (k - 1) → ℂ) ↦ prependFin hk p.1 p.2) := by
  rw [differentiable_pi]; intro i; dsimp only [prependFin]; split_ifs <;> fun_prop

/-- Joint holomorphy of `(z, w) ↦ prependFin hk z w` on any product `U ×ˢ V`. -/
theorem differentiableOn_prependFin {k : ℕ} (hk : 1 ≤ k) (U : Set ℂ)
    (V : Set (Fin (k - 1) → ℂ)) :
    DifferentiableOn ℂ (fun p : ℂ × (Fin (k - 1) → ℂ) ↦ prependFin hk p.1 p.2) (U ×ˢ V) :=
  (differentiable_prependFin hk).differentiableOn

/-- Joint continuity of `(z, w) ↦ prependFin hk z w` on any product `U ×ˢ V`. -/
theorem continuousOn_prependFin {k : ℕ} (hk : 1 ≤ k) (U : Set ℂ) (V : Set (Fin (k - 1) → ℂ)) :
    ContinuousOn (fun p : ℂ × (Fin (k - 1) → ℂ) ↦ prependFin hk p.1 p.2) (U ×ˢ V) :=
  (differentiableOn_prependFin hk U V).continuousOn

/-- Sum of coordinatewise differences between two `prependFin` tuples. -/
theorem sum_fin_prependFin {k : ℕ} (hk : 1 ≤ k) (z₁ z₂ : ℂ) (w₁ w₂ : Fin (k - 1) → ℂ) :
    ∑ j : Fin k, ‖prependFin hk z₁ w₁ j - prependFin hk z₂ w₂ j‖ =
      ‖z₁ - z₂‖ + ∑ i : Fin (k - 1), ‖w₁ i - w₂ i‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Fin.sum_univ_succ]; simp

/-- Two `prependFin` tuples evaluated at a shifted sequence agree with `fun i ↦ f (s + i)`. -/
theorem prependFin_shift_eq {k : ℕ} (hk : 1 ≤ k) (f g : ℂ → ℂ) (s : ℂ)
    (hfg : ∀ i : Fin (k - 1), g (s + ((i : ℕ) + 1 : ℂ)) = f (s + ((i : ℕ) + 1 : ℂ))) :
    prependFin hk (f s) (fun i : Fin (k - 1) ↦ g (s + ((i : ℕ) + 1 : ℂ))) =
      fun i : Fin k ↦ f (s + (i : ℂ)) := by
  ext i; rw [prependFin_apply]; split_ifs with hi
  · simp [hi]
  · have hi_pos : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero hi
    have hcast : (((i : ℕ) - 1 : ℕ) : ℂ) + 1 = (i : ℂ) := by
      have hnat : ((i : ℕ) - 1) + 1 = (i : ℕ) := Nat.sub_add_cancel hi_pos
      exact_mod_cast hnat
    simpa [hcast] using hfg ⟨(i : ℕ) - 1, by omega⟩

/-- Every point `A` of an open set `G ⊆ ℂ` admits `δ > 0` with `closedBall A (2 * δ) ⊆ G`. -/
theorem exists_closedBall_two_mul_subset {G : Set ℂ} (hG : IsOpen G) {A : ℂ} (hA : A ∈ G) :
    ∃ δ : ℝ, 0 < δ ∧ closedBall A (2 * δ) ⊆ G := by
  obtain ⟨r, hr, hrG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds hA)
  refine ⟨r / 2, half_pos hr, ?_⟩
  have h2 : 2 * (r / 2) = r := by ring
  rwa [h2]

/-- The left half-strip `{s ∈ S | s.re < -J}` of a horizontal strip `S` is open. -/
theorem leftHalfStrip_isOpen {S : Set ℂ} (hS : IsHorizontalStrip S) (J : ℝ) :
    IsOpen {s ∈ S | s.re < -J} :=
  hS.isOpen.inter (isOpen_lt Complex.continuous_re continuous_const)

/-- Left half-strips `{s ∈ S | s.re < -J}` are invariant under subtracting `m : ℕ`. -/
theorem leftHalfStrip_sub_nat {S : Set ℂ} (hS : IsHorizontalStrip S) (J : ℝ)
    {s : ℂ} (hs : s ∈ {s ∈ S | s.re < -J}) (m : ℕ) :
    s - (m : ℂ) ∈ {s ∈ S | s.re < -J} := by
  refine ⟨by simpa using hS.sub_real_mem hs.1 (m : ℝ), ?_⟩
  simp only [sub_re, natCast_re]; linarith [hs.2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Shifted intermediate points `s - j * k + (i + 1)` remain in `{s ∈ S | s.re < -J}` when
`1 ≤ j` and `i : Fin (k - 1)`. -/
theorem leftHalfStrip_shift_window {S : Set ℂ} (hS : IsHorizontalStrip S) {k : ℕ}
    (J : ℝ) {s : ℂ} (hs : s ∈ {s ∈ S | s.re < -J}) {j : ℕ} (hj : 1 ≤ j) (i : Fin (k - 1)) :
    s - ((j * k : ℕ) : ℂ) + ((i : ℕ) + 1 : ℂ) ∈ {s ∈ S | s.re < -J} := by
  have hjk_gt : (i : ℕ) + 1 < j * k :=
    lt_of_lt_of_le (by omega : (i : ℕ) + 1 < k) (Nat.le_mul_of_pos_left k hj)
  have hreal : -((j * k : ℕ) : ℝ) + ((i : ℕ) + 1 : ℝ) < 0 := by
    have : ((i : ℕ) + 1 : ℝ) < (j * k : ℕ) := by exact_mod_cast hjk_gt
    linarith
  have hshift : s - ((j * k : ℕ) : ℂ) + ((i : ℕ) + 1 : ℂ) =
      s + ((-((j * k : ℕ) : ℝ) + ((i : ℕ) + 1 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  refine ⟨hshift ▸ hS.add_real_mem hs.1 _, ?_⟩
  simp only [add_re, sub_re, natCast_re, one_re]; linarith [hs.2]

/-- Single-step shifted points `s - k + (i + 1)` remain in `{s ∈ S | s.re < -J}` for
`i : Fin (k - 1)`. -/
theorem leftHalfStrip_shift_window_one {S : Set ℂ} (hS : IsHorizontalStrip S) {k : ℕ}
    (J : ℝ) {s : ℂ} (hs : s ∈ {s ∈ S | s.re < -J}) (i : Fin (k - 1)) :
    s - (k : ℂ) + ((i : ℕ) + 1 : ℂ) ∈ {s ∈ S | s.re < -J} := by
  simpa only [one_mul] using leftHalfStrip_shift_window hS J hs le_rfl i

/-- Shifted points `s - k + i` remain in `{s ∈ S | s.re < -J}` for every `i : Fin k`. -/
theorem leftHalfStrip_shift_window_fin {S : Set ℂ} (hS : IsHorizontalStrip S) {k : ℕ}
    (J : ℝ) {s : ℂ} (hs : s ∈ {s ∈ S | s.re < -J}) (i : Fin k) :
    s - (k : ℂ) + (i : ℂ) ∈ {s ∈ S | s.re < -J} := by
  have hreal : -(k : ℝ) + (i : ℝ) < 0 := by
    have : (i : ℝ) < k := by exact_mod_cast i.isLt
    linarith
  have hshift : s - (k : ℂ) + (i : ℂ) = s + ((-(k : ℝ) + (i : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  refine ⟨hshift ▸ hS.add_real_mem hs.1 _, ?_⟩
  simp only [add_re, sub_re, natCast_re]; linarith [hs.2]

/-- Every left half-strip `{s ∈ S | s.re < -J}` of a horizontal strip `S` is nonempty. -/
theorem leftHalfStrip_nonempty {S : Set ℂ} (hS : IsHorizontalStrip S) (J : ℝ) :
    {s ∈ S | s.re < -J}.Nonempty := by
  obtain ⟨s₀, hs₀⟩ := hS.nonempty
  let r : ℝ := max 0 (s₀.re + J + 1)
  refine ⟨s₀ - (r : ℂ), by simpa using hS.sub_real_mem hs₀ r, ?_⟩
  simp only [sub_re, ofReal_re]; linarith [le_max_right 0 (s₀.re + J + 1)]

/-! ### Initial infinite-composition function `iterInit` -/

/-- Initial infinite-composition function `y₀(s, w)` for arbitrary order `k ≥ 1`:
`y₀(s, w) = Ω_{j=1}^∞ F(s - j k, prependFin hk z w) • z |_{z = A}`. -/
noncomputable def iterInit {k : ℕ} (F : ℂ → (Fin k → ℂ) → ℂ) (hk : 1 ≤ k) (A : ℂ)
    (w : Fin (k - 1) → ℂ) (s : ℂ) : ℂ :=
  limUnder atTop
    (fun m ↦ compLen (fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ)) (prependFin hk z w)) 1 m s A)

/-- Second-order (`k = 2`) specialization of `iterInit`: `y₀(s, w)` for `F : ℂ → ℂ → ℂ → ℂ`. -/
noncomputable def iterInit2 (F : ℂ → ℂ → ℂ → ℂ) (A w s : ℂ) : ℂ :=
  iterInit (fun s z ↦ F s (z 0) (z 1)) (Nat.le_succ 1) A (fun _ ↦ w) s

/-- Unfolding lemma for `iterInit`. -/
theorem iterInit_def {k : ℕ} (F : ℂ → (Fin k → ℂ) → ℂ) (hk : 1 ≤ k) (A : ℂ)
    (w : Fin (k - 1) → ℂ) (s : ℂ) :
    iterInit F hk A w s = limUnder atTop
      (fun m ↦ compLen (fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ)) (prependFin hk z w)) 1 m s A) := by
  unfold iterInit; rfl

/-- Unfolding lemma for `iterInit2`. -/
theorem iterInit2_def (F : ℂ → ℂ → ℂ → ℂ) (A w s : ℂ) :
    iterInit2 F A w s =
      iterInit (fun s z ↦ F s (z 0) (z 1)) (Nat.le_succ 1) A (fun _ ↦ w) s := by
  unfold iterInit2; rfl

private theorem differentiableOn_compLen_iterInit_joint {k : ℕ} (hk : 1 ≤ k) {S G : Set ℂ}
    (hS : IsHorizontalStrip S) {F : ℂ → (Fin k → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    (hF_maps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → F s z ∈ G) (J₀ : ℝ) (n m : ℕ) :
    DifferentiableOn ℂ
      (fun q : (ℂ × (Fin (k - 1) → ℂ)) × ℂ ↦
        compLen (fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ)) (prependFin hk z q.1.2))
          n m q.1.1 q.2)
      (({s ∈ S | s.re < -J₀} ×ˢ Set.univ.pi fun _ ↦ G) ×ˢ G) := by
  induction m generalizing n with
  | zero => simpa [compLen_zero] using differentiableOn_snd
  | succ m ih =>
    have hinner := ih (n + 1)
    have hmaps_inner : ∀ q ∈ ({s ∈ S | s.re < -J₀} ×ˢ Set.univ.pi fun _ ↦ G) ×ˢ G,
        compLen (fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ)) (prependFin hk z q.1.2))
          (n + 1) m q.1.1 q.2 ∈ G := fun ⟨⟨s, w⟩, z⟩ ⟨⟨hs, hw⟩, hz⟩ ↦
      mapsTo_compLen (fun j _ _ u hu ↦ hF_maps _ (leftHalfStrip_sub_nat hS J₀ hs (j * k)).1
        _ fun i ↦ prependFin_mem hk hu (fun r ↦ hw r (mem_univ r)) i) hz
    have hs_shift : DifferentiableOn ℂ
        (fun q : (ℂ × (Fin (k - 1) → ℂ)) × ℂ ↦ q.1.1 - ((n * k : ℕ) : ℂ))
        (({s ∈ S | s.re < -J₀} ×ˢ Set.univ.pi fun _ ↦ G) ×ˢ G) := by fun_prop
    have hw_proj : DifferentiableOn ℂ
        (fun q : (ℂ × (Fin (k - 1) → ℂ)) × ℂ ↦ q.1.2)
        (({s ∈ S | s.re < -J₀} ×ˢ Set.univ.pi fun _ ↦ G) ×ˢ G) := by fun_prop
    have htuple := (differentiableOn_prependFin hk univ univ).fun_comp (hinner.prodMk hw_proj)
      (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩)
    simpa only [compLen_succ] using hF_diff.fun_comp (hs_shift.prodMk htuple)
      fun ⟨⟨s, w⟩, z⟩ ⟨⟨hs, hw⟩, hz⟩ ↦ ⟨(leftHalfStrip_sub_nat hS J₀ hs (n * k)).1, fun i _ ↦
        prependFin_mem hk (hmaps_inner ((s, w), z) ⟨⟨hs, hw⟩, hz⟩) (fun r ↦ hw r (mem_univ r)) i⟩

private theorem compLen_shift_succ {H : ℕ → ℂ → ℂ → ℂ} (σ : ℂ → ℂ)
    (hH : ∀ j s z, H (j + 1) s z = H j (σ s) z) (n m : ℕ) (s z : ℂ) :
    compLen H (n + 1) m s z = compLen H n m (σ s) z := by
  induction m generalizing n with
  | zero => simp
  | succ m ih => rw [compLen_succ, compLen_succ, hH, ih (n + 1)]

section IterInitSec

variable {k : ℕ} (hk : 1 ≤ k) {S G : Set ℂ} (hS : IsHorizontalStrip S) (hG : IsOpen G)
  {A : ℂ} (hA : A ∈ G) {F : ℂ → (Fin k → ℂ) → ℂ}
  (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
    (S ×ˢ Set.univ.pi fun _ ↦ G))
  (hF_maps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → F s z ∈ G) {J₀ : ℝ}
  (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
    ∀ s ∈ S, s.re < -J₀ → ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)

include hk hS hG hA hF_diff hF_maps hF_sum

private theorem iterInit_local_uniform
    {s₀ : ℂ} (hs₀ : s₀ ∈ {s ∈ S | s.re < -J₀}) {w₀ : Fin (k - 1) → ℂ}
    (hw₀ : w₀ ∈ Set.univ.pi fun _ ↦ G) :
    ∃ U₁ ∈ 𝓝 s₀, ∃ U₂ ∈ 𝓝 w₀, U₁ ⊆ {s ∈ S | s.re < -J₀} ∧ U₂ ⊆ (Set.univ.pi fun _ ↦ G) ∧
      DifferentiableOn ℂ (fun p : ℂ × (Fin (k - 1) → ℂ) ↦ iterInit F hk A p.2 p.1) (U₁ ×ˢ U₂) ∧
      (∀ s ∈ U₁, ∀ w ∈ U₂, iterInit F hk A w s ∈ G) ∧
      (∀ s ∈ U₁, ∀ w ∈ U₂, Tendsto
        (fun m ↦ compLen (fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ)) (prependFin hk z w)) 1 m s A)
        atTop (𝓝 (iterInit F hk A w s))) := by
  classical
  let S_J : Set ℂ := {s ∈ S | s.re < -J₀}
  let WG : Set (Fin (k - 1) → ℂ) := Set.univ.pi fun _ ↦ G
  obtain ⟨δ, hδ, hball⟩ := exists_closedBall_two_mul_subset hG hA
  obtain ⟨ρ₁, hρ₁, hK₁⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((leftHalfStrip_isOpen hS J₀).mem_nhds hs₀)
  obtain ⟨ρ₂, hρ₂, hK₂⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_set_pi finite_univ fun _ _ ↦ hG).mem_nhds hw₀)
  let N_w : Set ℂ := closedBall A (2 * δ) ∪ ⋃ i : Fin (k - 1), closedBall (w₀ i) ρ₂
  have hNw_sub : N_w ⊆ G := union_subset hball (iUnion_subset fun i z hz ↦ by
    have hw'_mem : Function.update w₀ i z ∈ closedBall w₀ ρ₂ := by
      rw [mem_closedBall, dist_pi_le_iff hρ₂.le]; intro r
      by_cases hr_i : r = i
      · subst hr_i; simpa [mem_closedBall] using hz
      · simp [Function.update_of_ne hr_i, hρ₂.le]
    simpa using hK₂ hw'_mem i (mem_univ i))
  obtain ⟨c₀, hc₀, hbound₀⟩ := hF_sum N_w hNw_sub ((isCompact_closedBall A (2 * δ)).union
    (isCompact_iUnion fun i ↦ isCompact_closedBall (w₀ i) ρ₂))
  let c : ℕ → ℝ := fun j ↦ c₀ (j * k)
  have hc : Summable c := hc₀.comp_injective (mul_left_injective₀ (by omega : k ≠ 0))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hc.tendsto_atTop_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4)))
  let N₀ : ℕ := max 1 M₀
  have hN₀ : 1 ≤ N₀ := le_max_left 1 M₀
  have hsmall : ∀ j ≥ N₀, c j ≤ δ / 4 := fun j hj ↦ (hM₀ j ((le_max_right 1 M₀).trans hj)).le
  let U := ball s₀ ρ₁; let V := ball w₀ ρ₂
  have hU_SJ : U ⊆ S_J := ball_subset_closedBall.trans hK₁
  have hV_WG : V ⊆ WG := ball_subset_closedBall.trans hK₂
  let H : (Fin (k - 1) → ℂ) → ℕ → ℂ → ℂ → ℂ :=
    fun w j s' z ↦ F (s' - ((j * k : ℕ) : ℂ)) (prependFin hk z w)
  have hH_bound : ∀ j ≥ 1, ∀ s ∈ U, ∀ w ∈ V, ∀ z ∈ closedBall A (2 * δ),
      ‖H w j s z - A‖ ≤ c j := fun j hj s hs w hw z hz ↦
    hbound₀ (j * k) (Nat.mul_pos hj hk) s (hU_SJ hs).1 (hU_SJ hs).2 _ fun i ↦ prependFin_mem hk
      (Or.inl hz) (fun r ↦ Or.inr (mem_iUnion.mpr
        ⟨r, ball_subset_closedBall ((dist_pi_lt_iff hρ₂).mp hw r)⟩)) i
  have hcomp_small : ∀ m ≥ 1, ∀ j ≥ N₀, ∀ s ∈ U, ∀ w ∈ V, ∀ z ∈ closedBall A (2 * δ),
      ‖compLen (H w) j m s z - A‖ ≤ δ / 4 := fun m hm j hj s hs w hw z hz ↦
    norm_compLen_sub_le (N := closedBall A (2 * δ))
      (fun l hl s' hs' z' hz' ↦ by
        have hz'_b : z' ∈ closedBall A (2 * δ) := by
          rcases hz' with h | h; · exact h
          · exact closedBall_subset_closedBall (show δ / 4 ≤ 2 * δ by linarith) h
        exact (hH_bound l (hN₀.trans (hj.trans hl)) s' hs' w hw z' hz'_b).trans
          (hsmall l (hj.trans hl))) hm hs (Or.inl hz)
  have hdiff_z : ∀ m s w, s ∈ U → w ∈ V →
      DifferentiableOn ℂ (fun z' ↦ compLen (H w) N₀ m s z') G := fun m s w hs hw ↦
    (differentiableOn_compLen_iterInit_joint hk hS hF_diff hF_maps J₀ N₀ m).fun_comp
      ((differentiable_const (s, w)).prodMk differentiable_id).differentiableOn
      fun _ hz ↦ ⟨⟨hU_SJ hs, hV_WG hw⟩, hz⟩
  have hderiv_bound : ∀ m ≥ 1, ∀ s ∈ U, ∀ w ∈ V, ∀ z ∈ closedBall A δ,
      ‖deriv (fun z' ↦ compLen (H w) N₀ m s z') z‖ ≤ (2 : ℝ) / 3 := fun m hm s hs w hw z hz ↦ by
    have hsub_ball : ball z (3 * δ / 4) ⊆ closedBall A (2 * δ) := fun u hu ↦ by
      rw [mem_closedBall, dist_eq_norm]; rw [mem_ball, dist_eq_norm] at hu
      rw [mem_closedBall, dist_eq_norm] at hz
      calc ‖u - A‖ = ‖(u - z) + (z - A)‖ := by ring_nf
        _ ≤ ‖u - z‖ + ‖z - A‖ := norm_add_le _ _
        _ ≤ 2 * δ := by linarith
    have hmaps_z : MapsTo (fun z' ↦ compLen (H w) N₀ m s z') (ball z (3 * δ / 4))
        (closedBall (compLen (H w) N₀ m s z) (δ / 2)) := fun u hu ↦ by
      rw [mem_closedBall, dist_eq_norm]
      have hu_v := hcomp_small m hm N₀ le_rfl s hs w hw u (hsub_ball hu)
      have hz_v := hcomp_small m hm N₀ le_rfl s hs w hw z
        (closedBall_subset_closedBall (show δ ≤ 2 * δ by linarith) hz)
      calc ‖compLen (H w) N₀ m s u - compLen (H w) N₀ m s z‖
          = ‖(compLen (H w) N₀ m s u - A) - (compLen (H w) N₀ m s z - A)‖ := by ring_nf
        _ ≤ ‖compLen (H w) N₀ m s u - A‖ + ‖compLen (H w) N₀ m s z - A‖ := norm_sub_le _ _
        _ ≤ δ / 2 := by linarith
    refine (Complex.norm_deriv_le_div_of_mapsTo_ball ((hdiff_z m s w hs hw).mono
      fun u hu ↦ hball (hsub_ball hu)) hmaps_z (by positivity : 0 < 3 * δ / 4)).trans_eq ?_
    field_simp; norm_num
  have hlip : ∀ m ≥ 1, ∀ s ∈ U, ∀ w ∈ V, ∀ z₁ ∈ closedBall A δ, ∀ z₂ ∈ closedBall A δ,
      ‖compLen (H w) N₀ m s z₁ - compLen (H w) N₀ m s z₂‖ ≤ ((2 : ℝ) / 3) * ‖z₁ - z₂‖ :=
    fun m hm s hs w hw z₁ hz₁ z₂ hz₂ ↦ (convex_closedBall A δ).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ ((hdiff_z m s w hs hw).mono fun u hu ↦ hball
        (closedBall_subset_closedBall (show 3 * δ / 2 ≤ 2 * δ by linarith)
          (ball_subset_closedBall hu))).differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (show δ < 3 * δ / 2 by linarith) hz)))
      (hderiv_bound m hm s hs w hw) hz₂ hz₁
  have hstep_A : ∀ m ≥ 1, ∀ s ∈ U, ∀ w ∈ V,
      ‖compLen (H w) N₀ (m + 1) s A - compLen (H w) N₀ m s A‖ ≤
        ((2 : ℝ) / 3) * c (N₀ + m) := fun m hm s hs w hw ↦ by
    rw [compLen_succ_right]
    have hHA : H w (N₀ + m) s A ∈ closedBall A δ :=
      closedBall_subset_closedBall (show δ / 4 ≤ δ by linarith)
        (mem_closedBall_iff_norm.mpr
          ((hH_bound (N₀ + m) (by omega) s hs w hw A (mem_closedBall_self (by positivity))).trans
            (hsmall (N₀ + m) (by omega))))
    exact (hlip m hm s hs w hw _ hHA A (mem_closedBall_self hδ.le)).trans
      (mul_le_mul_of_nonneg_left
        (hH_bound (N₀ + m) (by omega) s hs w hw A (mem_closedBall_self (by positivity)))
        (by norm_num))
  let d_A : ℕ → ℂ × (Fin (k - 1) → ℂ) → ℂ := fun m p ↦
    compLen (H p.2) N₀ (m + 2) p.1 A - compLen (H p.2) N₀ (m + 1) p.1 A
  let F_tail : ℂ × (Fin (k - 1) → ℂ) → ℂ := fun p ↦
    compLen (H p.2) N₀ 1 p.1 A + ∑' m : ℕ, d_A m p
  have hunif_d : TendstoUniformlyOn (fun n p ↦ ∑ m ∈ Finset.range n, d_A m p)
      (fun p ↦ ∑' m : ℕ, d_A m p) atTop (U ×ˢ V) :=
    tendstoUniformlyOn_tsum_nat
      ((hc.comp_injective (i := fun m ↦ N₀ + (m + 1)) (fun _ _ h ↦ by dsimp at h; omega)).mul_left
        ((2 : ℝ) / 3))
      (fun m p hp ↦ by simpa [d_A, add_assoc] using hstep_A (m + 1) (by omega) p.1 hp.1 p.2 hp.2)
  have htend_tail_unif : TendstoUniformlyOn
      (fun m (p : ℂ × (Fin (k - 1) → ℂ)) ↦ compLen (H p.2) N₀ m p.1 A)
      F_tail atTop (U ×ˢ V) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_d ⊢; intro ε hε
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hunif_d ε hε)
    refine eventually_atTop.mpr ⟨M₁ + 1, fun m hm p hp ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have htele : (∑ j ∈ Finset.range r, d_A j p) =
        compLen (H p.2) N₀ (r + 1) p.1 A - compLen (H p.2) N₀ 1 p.1 A := by
      simpa only [d_A] using Finset.sum_range_sub (fun j ↦ compLen (H p.2) N₀ (j + 1) p.1 A) r
    have hsub : F_tail p - compLen (H p.2) N₀ (r + 1) p.1 A =
        (∑' j : ℕ, d_A j p) - ∑ j ∈ Finset.range r, d_A j p := by
      dsimp only [F_tail]; rw [htele]; ring
    rw [dist_eq_norm, hsub]
    simpa [dist_eq_norm] using hM₁ r (by omega) p hp
  have hFt_ball : ∀ p ∈ U ×ˢ V, F_tail p ∈ closedBall A (δ / 4) := fun p hp ↦
    isClosed_closedBall.mem_of_tendsto (htend_tail_unif.tendsto_at hp)
      (eventually_atTop.mpr ⟨1, fun m hm ↦ mem_closedBall_iff_norm.mpr
        (hcomp_small m hm N₀ le_rfl p.1 hp.1 p.2 hp.2 A (mem_closedBall_self (by positivity)))⟩)
  let U₁ := ball s₀ (ρ₁ / 2); let U₂ := ball w₀ (ρ₂ / 2)
  let C₁ := closedBall s₀ (ρ₁ / 2); let C₂ := closedBall w₀ (ρ₂ / 2)
  let Cz := closedBall A (δ / 2)
  have hC₁_U : C₁ ⊆ U := closedBall_subset_ball (half_lt_self hρ₁)
  have hC₂_V : C₂ ⊆ V := closedBall_subset_ball (half_lt_self hρ₂)
  have hU₁_SJ : U₁ ⊆ S_J := (ball_subset_closedBall.trans hC₁_U).trans hU_SJ
  have hU₂_WG : U₂ ⊆ WG := (ball_subset_closedBall.trans hC₂_V).trans hV_WG
  have hCz_G : Cz ⊆ G := (closedBall_subset_closedBall (show δ / 2 ≤ 2 * δ by linarith)).trans hball
  have hP_unif : UniformContinuousOn
      (fun q : (ℂ × (Fin (k - 1) → ℂ)) × ℂ ↦ compLen (H q.1.2) 1 (N₀ - 1) q.1.1 q.2)
      ((C₁ ×ˢ C₂) ×ˢ Cz) :=
    ((isCompact_closedBall s₀ (ρ₁ / 2)).prod (isCompact_closedBall w₀ (ρ₂ / 2)) |>.prod
      (isCompact_closedBall A (δ / 2))).uniformContinuousOn_of_continuous
      ((differentiableOn_compLen_iterInit_joint hk hS hF_diff hF_maps J₀ 1
        (N₀ - 1)).continuousOn.mono
        (prod_mono (prod_mono (hC₁_U.trans hU_SJ) (hC₂_V.trans hV_WG)) hCz_G))
  have hlim_Cz : ∀ p ∈ U₁ ×ˢ U₂, (p, F_tail p) ∈ (C₁ ×ˢ C₂) ×ˢ Cz := fun p hp ↦
    ⟨⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2⟩,
      closedBall_subset_closedBall (show δ / 4 ≤ δ / 2 by linarith) (hFt_ball p
        ⟨hC₁_U (ball_subset_closedBall hp.1), hC₂_V (ball_subset_closedBall hp.2)⟩)⟩
  have hpair_tend : TendstoUniformlyOn
      (fun m (p : ℂ × (Fin (k - 1) → ℂ)) ↦ (p, compLen (H p.2) N₀ m p.1 A))
      (fun p ↦ (p, F_tail p)) atTop (U₁ ×ˢ U₂) := by
    rw [Metric.tendstoUniformlyOn_iff] at htend_tail_unif ⊢; intro ε hε
    filter_upwards [htend_tail_unif ε hε] with m hm p hp
    simpa [Prod.dist_eq, max_lt_iff, hε] using
      hm p ⟨hC₁_U (ball_subset_closedBall hp.1), hC₂_V (ball_subset_closedBall hp.2)⟩
  have hmem_Cz : ∀ᶠ m in atTop, ∀ p ∈ U₁ ×ˢ U₂,
      (p, compLen (H p.2) N₀ m p.1 A) ∈ (C₁ ×ˢ C₂) ×ˢ Cz := by
    rw [Metric.tendstoUniformlyOn_iff] at htend_tail_unif
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (htend_tail_unif (δ / 4) (by positivity))
    refine eventually_atTop.mpr ⟨M₂, fun m hm p hp ↦ ⟨⟨ball_subset_closedBall hp.1,
      ball_subset_closedBall hp.2⟩, ?_⟩⟩
    have hp_UV : p ∈ U ×ˢ V :=
      ⟨hC₁_U (ball_subset_closedBall hp.1), hC₂_V (ball_subset_closedBall hp.2)⟩
    have hclose : ‖F_tail p - compLen (H p.2) N₀ m p.1 A‖ < δ / 4 := by
      simpa [dist_eq_norm] using hM₂ m hm p hp_UV
    have hFt_m : ‖F_tail p - A‖ ≤ δ / 4 := mem_closedBall_iff_norm.mp (hFt_ball p hp_UV)
    rw [mem_closedBall, dist_eq_norm]
    calc ‖compLen (H p.2) N₀ m p.1 A - A‖
        = ‖(F_tail p - A) - (F_tail p - compLen (H p.2) N₀ m p.1 A)‖ := by ring_nf
      _ ≤ ‖F_tail p - A‖ + ‖F_tail p - compLen (H p.2) N₀ m p.1 A‖ := norm_sub_le _ _
      _ ≤ δ / 2 := by linarith
  have hcomp_tend : TendstoUniformlyOn
      (fun m (p : ℂ × (Fin (k - 1) → ℂ)) ↦
        compLen (H p.2) 1 (N₀ - 1) p.1 (compLen (H p.2) N₀ m p.1 A))
      (fun p ↦ compLen (H p.2) 1 (N₀ - 1) p.1 (F_tail p)) atTop (U₁ ×ˢ U₂) :=
    hP_unif.comp_tendstoUniformlyOn_eventually hmem_Cz hlim_Cz hpair_tend
  have hshift_tend : TendstoUniformlyOn
      (fun m (p : ℂ × (Fin (k - 1) → ℂ)) ↦ compLen (H p.2) 1 m p.1 A)
      (fun p ↦ compLen (H p.2) 1 (N₀ - 1) p.1 (F_tail p)) atTop (U₁ ×ˢ U₂) := by
    rw [Metric.tendstoUniformlyOn_iff] at hcomp_tend ⊢; intro ε hε
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hcomp_tend ε hε)
    refine eventually_atTop.mpr ⟨M₂ + (N₀ - 1), fun m hm p hp ↦ ?_⟩
    have hsplit : m = (N₀ - 1) + (m - (N₀ - 1)) := by omega
    have hidx : 1 + (N₀ - 1) = N₀ := by omega
    rw [hsplit, compLen_add, hidx]; exact hM₂ (m - (N₀ - 1)) (by omega) p hp
  have hlim_eq : ∀ p ∈ U₁ ×ˢ U₂,
      iterInit F hk A p.2 p.1 = compLen (H p.2) 1 (N₀ - 1) p.1 (F_tail p) := fun p hp ↦ by
    rw [iterInit_def]
    exact (hshift_tend.tendsto_at hp).limUnder_eq
  refine ⟨U₁, ball_mem_nhds s₀ (half_pos hρ₁), U₂, ball_mem_nhds w₀ (half_pos hρ₂),
    hU₁_SJ, hU₂_WG, ?_, ?_, ?_⟩
  · exact ((hshift_tend.differentiableOn (Eventually.of_forall fun m ↦
      ((differentiableOn_compLen_iterInit_joint hk hS hF_diff hF_maps J₀ 1 m).fun_comp
        (differentiable_id.prodMk (differentiable_const A)).differentiableOn
        fun _ hp ↦ ⟨hp, hA⟩).mono (prod_mono hU₁_SJ hU₂_WG))
      (isOpen_ball.prod isOpen_ball)).congr fun p hp ↦ hlim_eq p hp)
  · intro s hs w hw; rw [hlim_eq (s, w) ⟨hs, hw⟩]
    exact mapsTo_compLen (fun j _ _ z hz ↦ hF_maps _
      (leftHalfStrip_sub_nat hS J₀ (hU₁_SJ hs) (j * k)).1 _ fun i ↦
        prependFin_mem hk hz (fun r ↦ hU₂_WG hw r (mem_univ r)) i)
      (hCz_G (hlim_Cz (s, w) ⟨hs, hw⟩).2)
  · intro s hs w hw; rw [hlim_eq (s, w) ⟨hs, hw⟩]; exact hshift_tend.tendsto_at ⟨hs, hw⟩

/-- Joint holomorphy of `(s, w) ↦ iterInit F hk A w s` on `{s ∈ S | s.re < -J₀} ×ˢ G^(k-1)`. -/
theorem iterInit_differentiableOn_joint :
    DifferentiableOn ℂ (fun p : ℂ × (Fin (k - 1) → ℂ) ↦ iterInit F hk A p.2 p.1)
      ({s ∈ S | s.re < -J₀} ×ˢ Set.univ.pi fun _ ↦ G) := by
  rintro ⟨s₀, w₀⟩ ⟨hs₀, hw₀⟩
  obtain ⟨U₁, hU₁, U₂, hU₂, _, _, hdiff, -, -⟩ :=
    iterInit_local_uniform hk hS hG hA hF_diff hF_maps hF_sum hs₀ hw₀
  exact (hdiff.differentiableAt (prod_mem_nhds hU₁ hU₂)).differentiableWithinAt

/-- Range inclusion for `iterInit`: `iterInit F hk A w` maps `{s ∈ S | s.re < -J₀}` into `G`. -/
theorem iterInit_mapsTo {w : Fin (k - 1) → ℂ} (hw : ∀ i, w i ∈ G) :
    MapsTo (iterInit F hk A w) {s ∈ S | s.re < -J₀} G := by
  intro s₀ hs₀
  obtain ⟨U₁, hU₁, U₂, hU₂, _, _, _, hmaps, -⟩ :=
    iterInit_local_uniform hk hS hG hA hF_diff hF_maps hF_sum hs₀ fun i _ ↦ hw i
  exact hmaps s₀ (mem_of_mem_nhds hU₁) w (mem_of_mem_nhds hU₂)

/-- Functional equation for `iterInit` on `{s ∈ S | s.re < -J₀}`:
`y₀(s, w) = F(s - k, prependFin hk (y₀(s - k, w)) w)`. -/
theorem iterInit_eq {w : Fin (k - 1) → ℂ} (hw : ∀ i, w i ∈ G)
    {s : ℂ} (hs : s ∈ {s ∈ S | s.re < -J₀}) :
    iterInit F hk A w s = F (s - (k : ℂ)) (prependFin hk (iterInit F hk A w (s - (k : ℂ))) w) := by
  let H : ℕ → ℂ → ℂ → ℂ := fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ)) (prependFin hk z w)
  have hH_shift : ∀ j s' z, H (j + 1) s' z = H j (s' - (k : ℂ)) z := fun j s' z ↦ by
    dsimp only [H]; congr 1; push_cast; ring
  have hsk_SJ : s - (k : ℂ) ∈ {s ∈ S | s.re < -J₀} := leftHalfStrip_sub_nat hS J₀ hs k
  obtain ⟨U₁, hU₁, U₂, hU₂, _, _, _, _, htend₁⟩ :=
    iterInit_local_uniform hk hS hG hA hF_diff hF_maps hF_sum hs fun i _ ↦ hw i
  obtain ⟨U₁', hU₁', U₂', hU₂', _, _, _, _, htend₂⟩ :=
    iterInit_local_uniform hk hS hG hA hF_diff hF_maps hF_sum hsk_SJ fun i _ ↦ hw i
  have hlhs := (htend₁ s (mem_of_mem_nhds hU₁) w (mem_of_mem_nhds hU₂)).comp
    (tendsto_add_atTop_nat 1)
  have hinner := htend₂ (s - (k : ℂ)) (mem_of_mem_nhds hU₁') w (mem_of_mem_nhds hU₂')
  have hF_at : ContinuousAt (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (s - (k : ℂ), prependFin hk (iterInit F hk A w (s - (k : ℂ))) w) :=
    hF_diff.continuousOn.continuousAt
      ((hS.isOpen.prod (isOpen_set_pi finite_univ fun _ _ ↦ hG)).mem_nhds
        ⟨hsk_SJ.1, fun i _ ↦ prependFin_mem hk
          (iterInit_mapsTo hk hS hG hA hF_diff hF_maps hF_sum hw hsk_SJ) hw i⟩)
  have harg_cont : ContinuousAt (fun z ↦ (s - (k : ℂ), prependFin hk z w))
      (iterInit F hk A w (s - (k : ℂ))) :=
    ((continuous_const (y := s - (k : ℂ))).prodMk ((differentiable_prependFin hk).continuous.comp
      (continuous_id.prodMk (continuous_const (y := w))))).continuousAt
  have hrhs : Tendsto (fun m ↦ compLen H 1 (m + 1) s A) atTop
      (𝓝 (F (s - (k : ℂ)) (prependFin hk (iterInit F hk A w (s - (k : ℂ))) w))) := by
    have hfun : (fun m ↦ compLen H 1 (m + 1) s A) =
        (fun m ↦ F (s - (k : ℂ)) (prependFin hk (compLen H 1 m (s - (k : ℂ)) A) w)) := by
      funext m; rw [compLen_succ, compLen_shift_succ (fun x ↦ x - (k : ℂ)) hH_shift 1 m s A]
      simp [H]
    rw [hfun]; exact (ContinuousAt.comp (f := fun z ↦ (s - (k : ℂ), prependFin hk z w))
      (g := fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2) hF_at harg_cont).tendsto.comp hinner
  exact tendsto_nhds_unique hlhs hrhs

/-- Shifted functional equation for `iterInit`: `y₀(s + k, w) = F(s, prependFin hk (y₀(s, w)) w)`.
-/
theorem iterInit_eq_add {w : Fin (k - 1) → ℂ} (hw : ∀ i, w i ∈ G)
    {s : ℂ} (hsk : s + (k : ℂ) ∈ {s ∈ S | s.re < -J₀}) :
    iterInit F hk A w (s + (k : ℂ)) = F s (prependFin hk (iterInit F hk A w s) w) := by
  simpa only [add_sub_cancel_right] using
    iterInit_eq hk hS hG hA hF_diff hF_maps hF_sum hw hsk

/-- Leftward limit `y₀(s, w) → A` as `Re(s) → -∞` uniformly on compact `w ∈ N^(k-1)`. -/
theorem iterInit_tendsto_left {N : Set ℂ} (hNG : N ⊆ G) (hN : IsCompact N) :
    ∀ ε > 0, ∃ J ≥ J₀, ∀ s ∈ S, s.re < -J → ∀ w : Fin (k - 1) → ℂ, (∀ i, w i ∈ N) →
      ‖iterInit F hk A w s - A‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := exists_closedBall_two_mul_subset hG hA
  obtain ⟨c, hc, hbound⟩ := hF_sum (N ∪ closedBall A (2 * δ)) (union_subset hNG hball)
    (hN.union (isCompact_closedBall A (2 * δ)))
  let η : ℝ := min (ε / 2) (δ / 4)
  have hη : 0 < η := lt_min (half_pos hε) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hc.tendsto_atTop_zero.eventually (Iio_mem_nhds hη))
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨max J₀ 0 + M, le_trans (le_max_left J₀ 0) (by linarith), fun s hs hs_re w hw ↦ ?_⟩
  have hs_SJ : s ∈ {s ∈ S | s.re < -J₀} := ⟨hs, by linarith [le_max_left J₀ 0]⟩
  have hs_shift_SJ : s + (M : ℂ) ∈ {s ∈ S | s.re < -J₀} :=
    ⟨hS.add_real_mem hs (M : ℝ), by simp only [add_re, natCast_re]; linarith [le_max_left J₀ 0]⟩
  obtain ⟨U₁, hU₁, U₂, hU₂, _, _, _, _, htend⟩ :=
    iterInit_local_uniform hk hS hG hA hF_diff hF_maps hF_sum hs_SJ fun i _ ↦ hNG (hw i)
  have hcomp_bd : ∀ m ≥ 1,
      ‖compLen (fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ)) (prependFin hk z w)) 1 m s A - A‖ ≤ η :=
    fun m hm ↦ norm_compLen_sub_le (S := {s}) (N := closedBall A (2 * δ))
      (fun j hj s' hs' z hz ↦ by
        rw [hs']
        have hz_ball : z ∈ closedBall A (2 * δ) := by
          rcases hz with h | h; · exact h
          · exact closedBall_subset_closedBall (show η ≤ 2 * δ by
              linarith [min_le_right (ε / 2) (δ / 4)]) h
        have heq : s - ((j * k : ℕ) : ℂ) = (s + (M : ℂ)) - ((M + j * k : ℕ) : ℂ) := by
          push_cast; ring
        rw [heq]
        exact (hbound (M + j * k) (le_trans (Nat.mul_pos hj hk) (Nat.le_add_left _ M))
          (s + (M : ℂ)) hs_shift_SJ.1 hs_shift_SJ.2 _
          (prependFin_mem hk (Or.inr hz_ball) fun i ↦ Or.inl (hw i))).trans
          (hM (M + j * k) (Nat.le_add_right M (j * k))).le)
      hm rfl (Or.inr (mem_closedBall_self hη.le))
  have hle_η : ‖iterInit F hk A w s - A‖ ≤ η := by
    have hmem : iterInit F hk A w s ∈ closedBall A η := isClosed_closedBall.mem_of_tendsto
      (htend s (mem_of_mem_nhds hU₁) w (mem_of_mem_nhds hU₂))
      (eventually_atTop.mpr ⟨1, fun m hm ↦ by
        simpa [mem_closedBall, dist_eq_norm] using hcomp_bd m hm⟩)
    simpa [mem_closedBall, dist_eq_norm] using hmem
  exact hle_η.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))

/-- Given `S_{J₀}`-uniform summability, `closedBall A (2 * δ) ⊆ G`, and `w₀ ∈ G^(k-1)`, there
exists `J ≥ J₀` such that on `S_J = {s ∈ S | s.re < -J}`, `F s w` lies within
`min (δ / 4) (lam * δ / 2)` of `A` on `(closedBall A (2 * δ))^k` (where
`lam = 1 / (2 * max 2 k)`) and `iterInit F hk A w₀` maps `S_J` into `closedBall A (δ / 4)`. -/
theorem exists_iterThreshold {δ : ℝ} (hδ : 0 < δ) (hball : closedBall A (2 * δ) ⊆ G)
    {w₀ : Fin (k - 1) → ℂ} (hw₀ : ∀ i, w₀ i ∈ G) :
    ∃ J ≥ J₀,
      (∀ s ∈ {s ∈ S | s.re < -J}, ∀ z ∈ Set.univ.pi (fun _ : Fin k ↦ closedBall A (2 * δ)),
        ‖F s z - A‖ ≤ min (δ / 4) ((1 / (2 * max (2 : ℝ) k)) * δ / 2)) ∧
      MapsTo (iterInit F hk A w₀) {s ∈ S | s.re < -J} (closedBall A (δ / 4)) := by
  let lam : ℝ := 1 / (2 * max (2 : ℝ) k)
  let M : ℝ := min (δ / 4) (lam * δ / 2)
  have hM : 0 < M := lt_min (by positivity) (by positivity)
  obtain ⟨c, hc, hbound⟩ := hF_sum (closedBall A (2 * δ) ∪ Set.range w₀)
    (union_subset hball (Set.range_subset_iff.mpr hw₀))
    ((isCompact_closedBall A (2 * δ)).union (Set.Finite.isCompact (Set.finite_range w₀)))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hc.tendsto_atTop_zero.eventually (Iio_mem_nhds hM))
  let K : ℕ := max 1 K₀
  let J : ℝ := max J₀ 0 + K
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hJJ₀ : J₀ ≤ J := le_trans (le_max_left J₀ 0) (by linarith)
  have hN₀_bound : ∀ s ∈ {s ∈ S | s.re < -J},
      ∀ z : Fin k → ℂ, (∀ i, z i ∈ closedBall A (2 * δ) ∪ Set.range w₀) →
        ‖F s z - A‖ ≤ M := fun s hs z hz ↦ by
    have hs_shift : s + (K : ℂ) ∈ {s ∈ S | s.re < -J₀} := ⟨hS.add_real_mem hs.1 (K : ℝ), by
      simp only [add_re, natCast_re]; linarith [hs.2, le_max_left J₀ 0]⟩
    have heq : s = (s + (K : ℂ)) - (K : ℂ) := by ring
    rw [heq]; exact (hbound K (le_max_left 1 K₀) (s + (K : ℂ)) hs_shift.1 hs_shift.2 z hz).trans
      (hK₀ K (le_max_right 1 K₀)).le
  refine ⟨J, hJJ₀, fun s hs z hz ↦ hN₀_bound s hs z fun i ↦ Or.inl (hz i (mem_univ i)),
    fun s hs ↦ ?_⟩
  have hs_SJ₀ : s ∈ {s ∈ S | s.re < -J₀} := ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith)⟩
  obtain ⟨U₁, hU₁, U₂, hU₂, _, _, _, _, htend⟩ :=
    iterInit_local_uniform hk hS hG hA hF_diff hF_maps hF_sum hs_SJ₀ fun i _ ↦ hw₀ i
  have hcomp_bd : ∀ m ≥ 1,
      ‖compLen (fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ)) (prependFin hk z w₀)) 1 m s A - A‖ ≤
        δ / 4 := fun m hm ↦ norm_compLen_sub_le (S := {s}) (N := closedBall A (2 * δ))
    (fun j hj s' hs' z hz ↦ by
      rw [hs']
      have hz_ball : z ∈ closedBall A (2 * δ) := by
        rcases hz with h | h; · exact h
        · exact closedBall_subset_closedBall (show δ / 4 ≤ 2 * δ by linarith) h
      exact (hN₀_bound _ (leftHalfStrip_sub_nat hS J hs (j * k)) _ fun i ↦ prependFin_mem hk
        (Or.inl hz_ball) (fun r ↦ Or.inr ⟨r, rfl⟩) i).trans (min_le_left _ _))
    hm rfl (Or.inr (mem_closedBall_self (by positivity)))
  exact isClosed_closedBall.mem_of_tendsto
    (htend s (mem_of_mem_nhds hU₁) w₀ (mem_of_mem_nhds hU₂))
    (eventually_atTop.mpr ⟨1, fun m hm ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hcomp_bd m hm⟩)

end IterInitSec

/-- Lifts second-order (`k = 2`) holomorphy, mapping, and left-half-strip summability hypotheses
for `F : ℂ → ℂ → ℂ → ℂ` to `Fin 2 → ℂ` tuple form. -/
theorem lift2_leftHalfStrip {S G : Set ℂ} {A : ℂ} {F : ℂ → ℂ → ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ ↦ F p.1 p.2.1 p.2.2) (S ×ˢ G ×ˢ G))
    (hF_maps : ∀ s ∈ S, ∀ z w, z ∈ G → w ∈ G → F s z w ∈ G) {J₀ : ℝ}
    (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ S, s.re < -J₀ → ∀ z ∈ N, ∀ w ∈ N, ‖F (s - j) z w - A‖ ≤ c j) :
    DifferentiableOn ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ F p.1 (p.2 0) (p.2 1))
      (S ×ˢ Set.univ.pi fun _ ↦ G) ∧
    (∀ s ∈ S, ∀ z : Fin 2 → ℂ, (∀ i, z i ∈ G) → F s (z 0) (z 1) ∈ G) ∧
    (∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ S, s.re < -J₀ → ∀ z : Fin 2 → ℂ, (∀ i, z i ∈ N) →
        ‖F (s - j) (z 0) (z 1) - A‖ ≤ c j) := by
  refine ⟨?_, fun s hs z hz ↦ hF_maps s hs (z 0) (z 1) (hz 0) (hz 1), fun N hNG hN ↦ ?_⟩
  · have hproj : Differentiable ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ (p.1, p.2 0, p.2 1)) := by fun_prop
    exact hF_diff.comp hproj.differentiableOn
      fun p hp ↦ ⟨hp.1, hp.2 0 (mem_univ 0), hp.2 1 (mem_univ 1)⟩
  · obtain ⟨c, hc, hle⟩ := hF_sum N hNG hN
    exact ⟨c, hc, fun j hj s hs hs_re z hz ↦ hle j hj s hs hs_re (z 0) (hz 0) (z 1) (hz 1)⟩

/-- Joint holomorphy of `iterInit2` on `{s ∈ S | s.re < -J₀} ×ˢ G`. -/
theorem iterInit2_differentiableOn {S G : Set ℂ} (hS : IsHorizontalStrip S) (hG : IsOpen G)
    {A : ℂ} (hA : A ∈ G) {F : ℂ → ℂ → ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ ↦ F p.1 p.2.1 p.2.2) (S ×ˢ G ×ˢ G))
    (hF_maps : ∀ s ∈ S, ∀ z w, z ∈ G → w ∈ G → F s z w ∈ G) {J₀ : ℝ}
    (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ S, s.re < -J₀ → ∀ z ∈ N, ∀ w ∈ N, ‖F (s - j) z w - A‖ ≤ c j) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ iterInit2 F A p.2 p.1) ({s ∈ S | s.re < -J₀} ×ˢ G) := by
  obtain ⟨hd, hm, hs⟩ := lift2_leftHalfStrip hF_diff hF_maps hF_sum
  have hcongr : (fun p : ℂ × ℂ ↦ iterInit2 F A p.2 p.1) =
      fun p : ℂ × ℂ ↦ iterInit (fun s z ↦ F s (z 0) (z 1)) (Nat.le_succ 1) A
        (fun _ ↦ p.2) p.1 := funext fun p ↦ iterInit2_def F A p.2 p.1
  rw [hcongr]
  exact (iterInit_differentiableOn_joint (Nat.le_succ 1) hS hG hA hd hm hs).comp
    (differentiableOn_fst.prodMk (differentiableOn_pi.mpr fun _ ↦ differentiableOn_snd))
    fun p hp ↦ ⟨hp.1, fun _ _ ↦ hp.2⟩

/-- Shifted functional equation for `iterInit2`: `y₀(s + 2, w) = F(s, y₀(s, w), w)`. -/
theorem iterInit2_eq_add {S G : Set ℂ} (hS : IsHorizontalStrip S) (hG : IsOpen G)
    {A : ℂ} (hA : A ∈ G) {F : ℂ → ℂ → ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ ↦ F p.1 p.2.1 p.2.2) (S ×ˢ G ×ˢ G))
    (hF_maps : ∀ s ∈ S, ∀ z w, z ∈ G → w ∈ G → F s z w ∈ G) {J₀ : ℝ}
    (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ S, s.re < -J₀ → ∀ z ∈ N, ∀ w ∈ N, ‖F (s - j) z w - A‖ ≤ c j)
    {w : ℂ} (hw : w ∈ G) {s : ℂ} (hs2 : s + 2 ∈ {s ∈ S | s.re < -J₀}) :
    iterInit2 F A w (s + 2) = F s (iterInit2 F A w s) w := by
  obtain ⟨hd, hm, hs⟩ := lift2_leftHalfStrip hF_diff hF_maps hF_sum
  rw [iterInit2_def, iterInit2_def]
  simpa using iterInit_eq_add (Nat.le_succ 1) hS hG hA hd hm hs
    (w := fun _ : Fin (2 - 1) ↦ w) (fun _ ↦ hw) (by simpa using hs2)

/-! ### Inductive infinite-composition sequence `iterStep`, `iterSeq`, `iterSeq2` -/

/-- One inductive infinite-composition step `iterStep` building `yₙ₊₁` from `prev = yₙ`:
`iterStep F hk A prev s = Ω_{j=1}^∞ F(s - j k, z, prev(s - j k + 1), ..., prev(s - j k + k - 1))`.
-/
noncomputable def iterStep {k : ℕ} (F : ℂ → (Fin k → ℂ) → ℂ) (hk : 1 ≤ k) (A : ℂ)
    (prev : ℂ → ℂ) (s : ℂ) : ℂ :=
  limUnder atTop (fun m ↦ compLen (fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ))
    (prependFin hk z fun i : Fin (k - 1) ↦ prev (s' - ((j * k : ℕ) : ℂ) + ((i : ℕ) + 1 : ℂ))))
    1 m s A)

/-- Unfolding lemma for `iterStep`. -/
theorem iterStep_def {k : ℕ} (F : ℂ → (Fin k → ℂ) → ℂ) (hk : 1 ≤ k) (A : ℂ)
    (prev : ℂ → ℂ) (s : ℂ) :
    iterStep F hk A prev s =
      limUnder atTop (fun m ↦ compLen (fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ))
        (prependFin hk z fun i : Fin (k - 1) ↦
          prev (s' - ((j * k : ℕ) : ℂ) + ((i : ℕ) + 1 : ℂ)))) 1 m s A) := by
  unfold iterStep; rfl

/-- Inductive sequence `yₙ` (`0 ↦ iterInit`, `n + 1 ↦ iterStep (iterSeq n)`). -/
noncomputable def iterSeq {k : ℕ} (F : ℂ → (Fin k → ℂ) → ℂ) (hk : 1 ≤ k) (A : ℂ)
    (w₀ : Fin (k - 1) → ℂ) : ℕ → ℂ → ℂ
  | 0 => iterInit F hk A w₀
  | n + 1 => iterStep F hk A (iterSeq F hk A w₀ n)

/-- Second-order (`k = 2`) specialization of `iterSeq`. -/
noncomputable def iterSeq2 (F : ℂ → ℂ → ℂ → ℂ) (A w₀ : ℂ) : ℕ → ℂ → ℂ :=
  iterSeq (fun s z ↦ F s (z 0) (z 1)) (Nat.le_succ 1) A (fun _ ↦ w₀)

/-- Definitional equality for `iterSeq2`. -/
theorem iterSeq2_def (F : ℂ → ℂ → ℂ → ℂ) (A w₀ : ℂ) :
    iterSeq2 F A w₀ =
      iterSeq (fun s z ↦ F s (z 0) (z 1)) (Nat.le_succ 1) A (fun _ ↦ w₀) := by
  unfold iterSeq2; rfl

/-- Unfolding lemma for `iterSeq` at `0`. -/
@[simp]
theorem iterSeq_zero {k : ℕ} (F : ℂ → (Fin k → ℂ) → ℂ) (hk : 1 ≤ k) (A : ℂ)
    (w₀ : Fin (k - 1) → ℂ) : iterSeq F hk A w₀ 0 = iterInit F hk A w₀ := by
  unfold iterSeq; rfl

/-- Unfolding lemma for `iterSeq` at `n + 1`. -/
@[simp]
theorem iterSeq_succ {k : ℕ} (F : ℂ → (Fin k → ℂ) → ℂ) (hk : 1 ≤ k) (A : ℂ)
    (w₀ : Fin (k - 1) → ℂ) (n : ℕ) :
    iterSeq F hk A w₀ (n + 1) = iterStep F hk A (iterSeq F hk A w₀ n) := by
  conv_lhs => unfold iterSeq

/-- Inductive step properties for `iterStep`: holomorphy on `S_J`, mapping into
`closedBall A (δ / 4)`, uniform convergence of `compLen` on `S_J ×ˢ closedBall A (2 * δ)`, and
functional equation. -/
theorem iterStep_props {k : ℕ} (hk : 1 ≤ k) {S G : Set ℂ}
    (hS : IsHorizontalStrip S) (hG : IsOpen G) {A : ℂ} {F : ℂ → (Fin k → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (S ×ˢ Set.univ.pi fun _ ↦ G))
    (hF_maps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → F s z ∈ G)
    {J₀ J : ℝ} (hJJ₀ : J₀ ≤ J)
    (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ S, s.re < -J₀ → ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)
    {δ : ℝ} (hδ : 0 < δ) (hball : closedBall A (2 * δ) ⊆ G)
    (hsmall : ∀ s ∈ {s ∈ S | s.re < -J},
      ∀ z ∈ Set.univ.pi (fun _ : Fin k ↦ closedBall A (2 * δ)), ‖F s z - A‖ ≤ δ / 4)
    {prev : ℂ → ℂ}
    (hprev_diff : DifferentiableOn ℂ prev {s ∈ S | s.re < -J})
    (hprev_maps : MapsTo prev {s ∈ S | s.re < -J} (closedBall A (δ / 4))) :
    DifferentiableOn ℂ (iterStep F hk A prev) {s ∈ S | s.re < -J} ∧
    MapsTo (iterStep F hk A prev) {s ∈ S | s.re < -J} (closedBall A (δ / 4)) ∧
    TendstoUniformlyOn (fun m (p : ℂ × ℂ) ↦ compLen (fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ))
      (prependFin hk z fun i : Fin (k - 1) ↦ prev (s' - ((j * k : ℕ) : ℂ) + ((i : ℕ) + 1 : ℂ))))
      1 m p.1 p.2)
      (fun p ↦ iterStep F hk A prev p.1) atTop ({s ∈ S | s.re < -J} ×ˢ closedBall A (2 * δ)) ∧
    (∀ s ∈ {s ∈ S | s.re < -J}, iterStep F hk A prev s = F (s - (k : ℂ))
      (prependFin hk (iterStep F hk A prev (s - (k : ℂ)))
        fun i : Fin (k - 1) ↦ prev (s - (k : ℂ) + ((i : ℕ) + 1 : ℂ)))) := by
  let S_J : Set ℂ := {s ∈ S | s.re < -J}
  have hball_sub : closedBall A (δ / 4) ⊆ closedBall A (2 * δ) :=
    closedBall_subset_closedBall (by linarith)
  have hprev_G : ∀ {s}, s ∈ S_J → prev s ∈ G := fun hs ↦ hball (hball_sub (hprev_maps hs))
  let H : ℕ → ℂ → ℂ → ℂ := fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ))
    (prependFin hk z fun i : Fin (k - 1) ↦ prev (s' - ((j * k : ℕ) : ℂ) + ((i : ℕ) + 1 : ℂ)))
  have hH_diff : ∀ j ≥ 1, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ H j p.1 p.2) (S_J ×ˢ G) :=
    fun j hj ↦ hF_diff.fun_comp ((differentiableOn_fst.sub_const _).prodMk
      ((differentiableOn_prependFin hk univ univ).comp (s := S_J ×ˢ G) (differentiableOn_snd.prodMk
        (differentiableOn_pi.mpr fun i ↦
          hprev_diff.comp ((differentiableOn_fst.sub_const _).add_const _)
            fun (p : ℂ × ℂ) hp ↦ leftHalfStrip_shift_window hS J hp.1 hj i))
        fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩))
      fun ⟨s', z'⟩ ⟨hs', hz'⟩ ↦ ⟨(leftHalfStrip_sub_nat hS J hs' (j * k)).1, fun i _ ↦
        prependFin_mem hk hz' (fun r ↦ hprev_G (leftHalfStrip_shift_window hS J hs' hj r)) i⟩
  have hH_maps : ∀ j ≥ 1, ∀ s ∈ S_J, ∀ z ∈ G, H j s z ∈ G := fun j hj s hs z hz ↦
    hF_maps _ (leftHalfStrip_sub_nat hS J hs (j * k)).1 _ fun i ↦
      prependFin_mem hk hz (fun r ↦ hprev_G (leftHalfStrip_shift_window hS J hs hj r)) i
  obtain ⟨c₀, hc₀, hbound₀⟩ := hF_sum (closedBall A (2 * δ)) hball (isCompact_closedBall A (2 * δ))
  let c : ℕ → ℝ := fun j ↦ if 1 ≤ j then min (c₀ (j * k)) (δ / 4) else 0
  have hc : Summable c := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
      ((summable_nat_add_iff 1).mpr (hc₀.comp_injective (mul_left_injective₀ (by omega : k ≠ 0))))
    · have hj : 1 ≤ j + 1 := by omega
      simp only [c, hj, ↓reduceIte]
      obtain ⟨s₀, hs₀⟩ := leftHalfStrip_nonempty hS J₀
      exact le_min ((norm_nonneg _).trans (hbound₀ ((j + 1) * k) (Nat.mul_pos hj hk) s₀ hs₀.1 hs₀.2
        (fun _ ↦ A) (fun _ ↦ mem_closedBall_self (by positivity)))) (by positivity)
    · have hj : 1 ≤ j + 1 := by omega
      simp only [c, hj, ↓reduceIte]; exact min_le_left _ _
  have hc_bound : ∀ j ≥ 1, ∀ s ∈ S_J, ∀ z ∈ closedBall A (2 * δ) ∪ closedBall A (2 * δ),
      ‖H j s z - A‖ ≤ c j := fun j hj s hs z hz ↦ by
    have hz_ball : z ∈ closedBall A (2 * δ) := by rcases hz with h | h <;> exact h
    simp only [c, hj, ↓reduceIte]
    have hs_SJ₀ : s ∈ {s ∈ S | s.re < -J₀} := ⟨hs.1, lt_of_lt_of_le hs.2 (by linarith)⟩
    exact le_min (hbound₀ (j * k) (Nat.mul_pos hj hk) s hs_SJ₀.1 hs_SJ₀.2 _ fun i ↦
      prependFin_mem hk hz_ball
        (fun r ↦ hball_sub (hprev_maps (leftHalfStrip_shift_window hS J hs hj r))) i)
      (hsmall (s - ((j * k : ℕ) : ℂ)) (leftHalfStrip_sub_nat hS J hs (j * k)) _ fun i _ ↦
        prependFin_mem hk hz_ball
          (fun r ↦ hball_sub (hprev_maps (leftHalfStrip_shift_window hS J hs hj r))) i)
  have hc_small : ∀ j ≥ 1, c j ≤ δ / 4 := fun j hj ↦ by simp only [c, hj, ↓reduceIte, min_le_right]
  obtain ⟨F_lim, hFl_diff, _, hFl_tend⟩ := thmA_uniform_of_small
    (leftHalfStrip_isOpen hS J) hδ hball hH_diff hH_maps hc hc_bound hc_small
  have hFl_eq : ∀ s ∈ S_J, iterStep F hk A prev s = F_lim s := fun s hs ↦ by
    rw [iterStep_def]
    exact (hFl_tend.tendsto_at (x := (s, A)) ⟨hs, mem_closedBall_self (by positivity)⟩).limUnder_eq
  have hstep_maps : MapsTo (iterStep F hk A prev) S_J (closedBall A (δ / 4)) := fun s hs ↦ by
    have htend : Tendsto (fun m ↦ compLen H 1 m s A) atTop (𝓝 (iterStep F hk A prev s)) := by
      rw [hFl_eq s hs]
      exact hFl_tend.tendsto_at (x := (s, A)) ⟨hs, mem_closedBall_self (by positivity)⟩
    exact isClosed_closedBall.mem_of_tendsto htend (eventually_atTop.mpr ⟨1, fun m hm ↦
      mem_closedBall_iff_norm.mpr (norm_compLen_sub_le (S := S_J) (N := closedBall A (2 * δ))
        (r := δ / 4)
        (fun j hj s' hs' z' hz' ↦ by
          have hz'_b : z' ∈ closedBall A (2 * δ) := by
            rcases hz' with h | h; · exact h
            · exact hball_sub h
          exact (hc_bound j hj s' hs' z' (Or.inl hz'_b)).trans (hc_small j hj))
        hm hs (Or.inr (mem_closedBall_self (by positivity))))⟩)
  refine ⟨hFl_diff.congr (fun s hs ↦ hFl_eq s hs), hstep_maps,
    hFl_tend.congr_right fun ⟨s, _⟩ ⟨hs, _⟩ ↦ (hFl_eq s hs).symm, fun s hs ↦ ?_⟩
  have hsk_SJ : s - (k : ℂ) ∈ S_J := leftHalfStrip_sub_nat hS J hs k
  have hH_shift : ∀ j s' z, H (j + 1) s' z = H j (s' - (k : ℂ)) z := fun j s' z ↦ by
    dsimp only [H]
    have h1 : s' - (((j + 1) * k : ℕ) : ℂ) = (s' - (k : ℂ)) - ((j * k : ℕ) : ℂ) := by
      push_cast; ring
    rw [h1]
  have htend_lhs : Tendsto (fun m ↦ compLen H 1 (m + 1) s A) atTop
      (𝓝 (iterStep F hk A prev s)) := by
    rw [hFl_eq s hs]
    exact (hFl_tend.tendsto_at (x := (s, A))
      ⟨hs, mem_closedBall_self (by positivity)⟩).comp (tendsto_add_atTop_nat 1)
  have hinner : Tendsto (fun m ↦ compLen H 1 m (s - (k : ℂ)) A) atTop
      (𝓝 (iterStep F hk A prev (s - (k : ℂ)))) := by
    rw [hFl_eq (s - (k : ℂ)) hsk_SJ]
    exact hFl_tend.tendsto_at (x := (s - (k : ℂ), A)) ⟨hsk_SJ, mem_closedBall_self (by positivity)⟩
  let w_s : Fin (k - 1) → ℂ := fun i ↦ prev (s - (k : ℂ) + ((i : ℕ) + 1 : ℂ))
  have hF_at : ContinuousAt (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
      (s - (k : ℂ), prependFin hk (iterStep F hk A prev (s - (k : ℂ))) w_s) :=
    hF_diff.continuousOn.continuousAt
      ((hS.isOpen.prod (isOpen_set_pi finite_univ fun _ _ ↦ hG)).mem_nhds ⟨hsk_SJ.1, fun i _ ↦
        prependFin_mem hk (hball (hball_sub (hstep_maps hsk_SJ)))
          (fun r ↦ hprev_G (leftHalfStrip_shift_window_one hS J hs r)) i⟩)
  have harg_cont : ContinuousAt (fun z ↦ (s - (k : ℂ), prependFin hk z w_s))
      (iterStep F hk A prev (s - (k : ℂ))) :=
    ((continuous_const (y := s - (k : ℂ))).prodMk ((differentiable_prependFin hk).continuous.comp
      (continuous_id.prodMk (continuous_const (y := w_s))))).continuousAt
  have hrhs : Tendsto (fun m ↦ compLen H 1 (m + 1) s A) atTop
      (𝓝 (F (s - (k : ℂ)) (prependFin hk (iterStep F hk A prev (s - (k : ℂ))) w_s))) := by
    have hfun : (fun m ↦ compLen H 1 (m + 1) s A) =
        (fun m ↦ F (s - (k : ℂ)) (prependFin hk (compLen H 1 m (s - (k : ℂ)) A) w_s)) := by
      funext m; rw [compLen_succ, compLen_shift_succ (fun x ↦ x - (k : ℂ)) hH_shift 1 m s A]
      simp [H, w_s]
    rw [hfun]; exact (ContinuousAt.comp (f := fun z ↦ (s - (k : ℂ), prependFin hk z w_s))
      (g := fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2) hF_at harg_cont).tendsto.comp hinner
  exact tendsto_nhds_unique htend_lhs hrhs

section IterSeqSec

variable {k : ℕ} (hk : 1 ≤ k) {S G : Set ℂ} (hS : IsHorizontalStrip S) (hG : IsOpen G)
  {A : ℂ} (hA : A ∈ G) {F : ℂ → (Fin k → ℂ) → ℂ}
  (hF_diff : DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ F p.1 p.2)
    (S ×ˢ Set.univ.pi fun _ ↦ G))
  (hF_maps : ∀ s ∈ S, ∀ z : Fin k → ℂ, (∀ i, z i ∈ G) → F s z ∈ G)
  {J₀ J : ℝ} (hJJ₀ : J₀ ≤ J)
  (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
    ∀ s ∈ S, s.re < -J₀ → ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖F (s - j) z - A‖ ≤ c j)
  {δ : ℝ} (hδ : 0 < δ) (hball : closedBall A (2 * δ) ⊆ G)
  (hsmall : ∀ s ∈ {s ∈ S | s.re < -J},
    ∀ z ∈ Set.univ.pi (fun _ : Fin k ↦ closedBall A (2 * δ)), ‖F s z - A‖ ≤ δ / 4)
  {w₀ : Fin (k - 1) → ℂ} (hw₀ : ∀ i, w₀ i ∈ G)
  (hinit_maps : MapsTo (iterInit F hk A w₀) {s ∈ S | s.re < -J} (closedBall A (δ / 4)))

include hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hball hsmall hw₀ hinit_maps

/-- All inductive properties of `iterSeq`: for every `n : ℕ`, `yₙ` is holomorphic on `S_J`, maps
`S_J` into `closedBall A (δ / 4)`, its defining `compLen` converges uniformly on
`S_J ×ˢ closedBall A (2 * δ)` to `yₙ₊₁`, and `yₙ₊₁` satisfies the inductive transfer equations.
-/
theorem iterSeq_props (n : ℕ) :
    DifferentiableOn ℂ (iterSeq F hk A w₀ n) {s ∈ S | s.re < -J} ∧
    MapsTo (iterSeq F hk A w₀ n) {s ∈ S | s.re < -J} (closedBall A (δ / 4)) ∧
    TendstoUniformlyOn (fun m (p : ℂ × ℂ) ↦ compLen (fun j s' z ↦ F (s' - ((j * k : ℕ) : ℂ))
      (prependFin hk z fun i : Fin (k - 1) ↦
        iterSeq F hk A w₀ n (s' - ((j * k : ℕ) : ℂ) + ((i : ℕ) + 1 : ℂ)))) 1 m p.1 p.2)
      (fun p ↦ iterSeq F hk A w₀ (n + 1) p.1) atTop ({s ∈ S | s.re < -J} ×ˢ closedBall A (2 * δ)) ∧
    (∀ s ∈ {s ∈ S | s.re < -J}, iterSeq F hk A w₀ (n + 1) s = F (s - (k : ℂ))
      (prependFin hk (iterSeq F hk A w₀ (n + 1) (s - (k : ℂ)))
        fun i : Fin (k - 1) ↦ iterSeq F hk A w₀ n (s - (k : ℂ) + ((i : ℕ) + 1 : ℂ)))) := by
  have hdm : ∀ m : ℕ, DifferentiableOn ℂ (iterSeq F hk A w₀ m) {s ∈ S | s.re < -J} ∧
      MapsTo (iterSeq F hk A w₀ m) {s ∈ S | s.re < -J} (closedBall A (δ / 4)) := by
    intro m; induction m with
    | zero =>
      rw [iterSeq_zero]
      exact ⟨(iterInit_differentiableOn_joint hk hS hG hA hF_diff hF_maps hF_sum).comp
        (differentiableOn_id.prodMk (differentiableOn_const w₀))
        fun s hs ↦ ⟨⟨hs.1, lt_of_lt_of_le hs.2 (by linarith)⟩, fun i _ ↦ hw₀ i⟩, hinit_maps⟩
    | succ m ih =>
      rw [iterSeq_succ]
      obtain ⟨hd, hm, -, -⟩ :=
        iterStep_props hk hS hG hF_diff hF_maps hJJ₀ hF_sum hδ hball hsmall ih.1 ih.2
      exact ⟨hd, hm⟩
  obtain ⟨hdn, hmn⟩ := hdm n
  obtain ⟨_, _, htend, heq⟩ :=
    iterStep_props hk hS hG hF_diff hF_maps hJJ₀ hF_sum hδ hball hsmall hdn hmn
  rw [iterSeq_succ]
  exact ⟨hdn, hmn, htend, heq⟩

/-- Shifted inductive functional equation on `S_J`:
`y_{n+1}(s + k) = F(s, y_{n+1}(s), y_n(s + 1), ..., y_n(s + k - 1))` whenever `s + k ∈ S_J`. -/
theorem iterSeq_eq_add (n : ℕ) {s : ℂ} (hsk : s + (k : ℂ) ∈ {s ∈ S | s.re < -J}) :
    iterSeq F hk A w₀ (n + 1) (s + (k : ℂ)) =
      F s (prependFin hk (iterSeq F hk A w₀ (n + 1) s)
        fun i : Fin (k - 1) ↦ iterSeq F hk A w₀ n (s + ((i : ℕ) + 1 : ℂ))) := by
  simpa only [add_sub_cancel_right] using
    (iterSeq_props hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hball hsmall hw₀ hinit_maps n).2.2.2
      (s + (k : ℂ)) hsk

/-- Uniform pairwise difference bound `‖yₙ(s) - yₘ(s)‖ ≤ δ / 2` for `s ∈ {s ∈ S | s.re < -J}`. -/
theorem iterSeq_diff_le (n m : ℕ) {s : ℂ} (hs : s ∈ {s ∈ S | s.re < -J}) :
    ‖iterSeq F hk A w₀ n s - iterSeq F hk A w₀ m s‖ ≤ δ / 2 := by
  have hmaps : ∀ r, ‖iterSeq F hk A w₀ r s - A‖ ≤ δ / 4 := fun r ↦
    mem_closedBall_iff_norm.mp
      ((iterSeq_props hk hS hG hA hF_diff hF_maps hJJ₀ hF_sum hδ hball hsmall hw₀
        hinit_maps r).2.1 hs)
  calc ‖iterSeq F hk A w₀ n s - iterSeq F hk A w₀ m s‖
      = ‖(iterSeq F hk A w₀ n s - A) - (iterSeq F hk A w₀ m s - A)‖ := by ring_nf
    _ ≤ ‖iterSeq F hk A w₀ n s - A‖ + ‖iterSeq F hk A w₀ m s - A‖ := norm_sub_le _ _
    _ ≤ δ / 2 := by linarith [hmaps n, hmaps m]

end IterSeqSec

/-- Second-order (`k = 2`) properties of `iterSeq2`: holomorphy, `closedBall A (δ / 4)` bound,
and functional equation `y_{n+1}(s + 2) = F(s, y_{n+1}(s), y_n(s + 1))` when `s + 2 ∈ S_J`. -/
theorem iterSeq2_props {S G : Set ℂ} (hS : IsHorizontalStrip S) (hG : IsOpen G)
    {A : ℂ} (hA : A ∈ G) {F : ℂ → ℂ → ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ ↦ F p.1 p.2.1 p.2.2) (S ×ˢ G ×ˢ G))
    (hF_maps : ∀ s ∈ S, ∀ z w, z ∈ G → w ∈ G → F s z w ∈ G)
    {J₀ J : ℝ} (hJJ₀ : J₀ ≤ J)
    (hF_sum : ∀ N ⊆ G, IsCompact N → ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ s ∈ S, s.re < -J₀ → ∀ z ∈ N, ∀ w ∈ N, ‖F (s - j) z w - A‖ ≤ c j)
    {δ : ℝ} (hδ : 0 < δ) (hball : closedBall A (2 * δ) ⊆ G)
    (hsmall : ∀ s ∈ {s ∈ S | s.re < -J},
      ∀ z ∈ closedBall A (2 * δ), ∀ w ∈ closedBall A (2 * δ), ‖F s z w - A‖ ≤ δ / 4)
    {w₀ : ℂ} (hw₀ : w₀ ∈ G)
    (hinit_maps : MapsTo (iterInit2 F A w₀) {s ∈ S | s.re < -J} (closedBall A (δ / 4)))
    (n : ℕ) :
    DifferentiableOn ℂ (iterSeq2 F A w₀ n) {s ∈ S | s.re < -J} ∧
    MapsTo (iterSeq2 F A w₀ n) {s ∈ S | s.re < -J} (closedBall A (δ / 4)) ∧
    (∀ s : ℂ, s + 2 ∈ {s ∈ S | s.re < -J} →
      iterSeq2 F A w₀ (n + 1) (s + 2) =
        F s (iterSeq2 F A w₀ (n + 1) s) (iterSeq2 F A w₀ n (s + 1))) := by
  obtain ⟨hd, hm, hs⟩ := lift2_leftHalfStrip hF_diff hF_maps hF_sum
  have hsmall' : ∀ s ∈ {s ∈ S | s.re < -J},
      ∀ z ∈ Set.univ.pi (fun _ : Fin 2 ↦ closedBall A (2 * δ)), ‖F s (z 0) (z 1) - A‖ ≤ δ / 4 :=
    fun s h z hz ↦ hsmall s h (z 0) (hz 0 (mem_univ 0)) (z 1) (hz 1 (mem_univ 1))
  have hinit_maps' : MapsTo
      (iterInit (fun s z ↦ F s (z 0) (z 1)) (Nat.le_succ 1) A (fun _ ↦ w₀))
      {s ∈ S | s.re < -J} (closedBall A (δ / 4)) := by
    intro s hs_mem
    rw [← iterInit2_def F A w₀ s]
    exact hinit_maps hs_mem
  rw [iterSeq2_def]
  obtain ⟨h1, h2, _, _⟩ := iterSeq_props (Nat.le_succ 1) hS hG hA hd hm hJJ₀ hs hδ hball
    hsmall' (w₀ := fun _ ↦ w₀) (fun _ ↦ hw₀) hinit_maps' n
  refine ⟨h1, h2, fun s hs2 ↦ ?_⟩
  simpa using
    iterSeq_eq_add (Nat.le_succ 1) hS hG hA hd hm hJJ₀ hs hδ hball hsmall'
      (w₀ := fun _ ↦ w₀) (fun _ ↦ hw₀) hinit_maps' n (by simpa using hs2)

end Papers.arxiv_2103_09292

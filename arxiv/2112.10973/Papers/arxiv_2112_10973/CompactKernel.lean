module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10973.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance Equivalence, Compact Neighborhood Kernels, and Degree/Counting Bounds

Formalizes Section 4.1 and Section 4.2.1 of *Minimizing Congestion for Balanced Dominators*
(`arXiv:2112.10973`) unconditionally under standard Lean axioms:

1. **Theorem `thm:min-var-square-relation`** (`main.tex:659-662`): minimizing piece-size variance
   is equivalent to minimizing piece-size square sum (`isOptimalBNP_iff_min_pieceSquareSum`).
2. **Definition `def:compact-nbr-knl`** (`main.tex:822-839`): DAG dominator theory on the
   neighborhood kernel `H`, exact characterization `sameLandmark_iff_topDominator_eq`, and
   existence and uniqueness (`canonicalCompactKernel`, `compactKernel_eq_canonical`).
3. **Lemma `lem:compact-nbr-knl-in-degree`** (`main.tex:845-846`, `938-939`): the in-degree of
   every vertex in `H_c` is at most its in-degree in `H`, hence at most `G.degree u` and
   `maxDegree G`. Also derives the combinatorial bound `|ValidPartitions| ≤ Δ^k` used by
   Theorem `thm:bnp-fpt` (`main.tex:931-944`).
-/

public section

namespace Papers.arxiv_2112_10973

open Finset SimpleGraph

/-! ### Theorem `thm:min-var-square-relation`: Variance vs. Square Sum (`main.tex:659-662`) -/

section VarianceSquareSum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Algebraic identity relating piece-size population variance and piece-size square sum. -/
theorem pieceVariance_eq_pieceSquareSum_div {L : Finset V} (hL : L.Nonempty) {assign : V → V}
    (hmap : ∀ v, assign v ∈ L) :
    pieceVariance L assign =
      (pieceSquareSum L assign : ℝ) / (L.card : ℝ) -
        ((Fintype.card V : ℝ) / (L.card : ℝ)) ^ 2 := by
  have hLpos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL.card_pos
  have hLne : (L.card : ℝ) ≠ 0 := ne_of_gt hLpos
  set μ : ℝ := (Fintype.card V : ℝ) / (L.card : ℝ)
  have hsum : ∑ u ∈ L, ((piece assign u).card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast sum_card_piece hmap
  have hsq : ∑ u ∈ L, ((piece assign u).card : ℝ) ^ 2 = (pieceSquareSum L assign : ℝ) := by
    rw [pieceSquareSum_eq_sum]; push_cast; rfl
  have hexpand : ∑ u ∈ L, (((piece assign u).card : ℝ) - μ) ^ 2 =
      (pieceSquareSum L assign : ℝ) - (L.card : ℝ) * μ ^ 2 := by
    have h1 : ∑ u ∈ L, (((piece assign u).card : ℝ) - μ) ^ 2 =
        (∑ u ∈ L, ((piece assign u).card : ℝ) ^ 2) -
        2 * μ * (∑ u ∈ L, ((piece assign u).card : ℝ)) +
        ∑ _u ∈ L, μ ^ 2 := by
      have hterm : ∀ u ∈ L, (((piece assign u).card : ℝ) - μ) ^ 2 =
          ((piece assign u).card : ℝ) ^ 2 - 2 * μ * ((piece assign u).card : ℝ) + μ ^ 2 := by
        intro u _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    rw [h1, hsq, hsum, Finset.sum_const, nsmul_eq_mul]
    have hmul : (L.card : ℝ) * μ = (Fintype.card V : ℝ) := mul_div_cancel₀ _ hLne
    nlinarith
  rw [pieceVariance_eq_div, hexpand, sub_div, mul_div_cancel_left₀ _ hLne]

/-- For fixed nonempty `L`, comparing `pieceVariance` is equivalent to comparing `pieceSquareSum`.
-/
theorem pieceVariance_le_iff_pieceSquareSum_le {L : Finset V} (hL : L.Nonempty)
    {assign₁ assign₂ : V → V} (h1 : ∀ v, assign₁ v ∈ L) (h2 : ∀ v, assign₂ v ∈ L) :
    pieceVariance L assign₁ ≤ pieceVariance L assign₂ ↔
      pieceSquareSum L assign₁ ≤ pieceSquareSum L assign₂ := by
  have hLpos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL.card_pos
  rw [pieceVariance_eq_pieceSquareSum_div hL h1, pieceVariance_eq_pieceSquareSum_div hL h2,
    sub_le_sub_iff_right, div_le_div_iff_of_pos_right hLpos]
  exact Nat.cast_le

/-- **Theorem `thm:min-var-square-relation`** (`main.tex:659-662`):
a neighborhood partitioning minimizes piece-size variance iff it minimizes the square sum of
piece sizes. -/
theorem isOptimalBNP_iff_min_pieceSquareSum {G : SimpleGraph V} {L : Finset V} (hL : L.Nonempty)
    {assign : V → V} :
    IsOptimalBNP G L assign ↔
      IsNeighborhoodPartition G L assign ∧
        ∀ assign', IsNeighborhoodPartition G L assign' →
          pieceSquareSum L assign ≤ pieceSquareSum L assign' := by
  rw [isOptimalBNP_iff]
  constructor
  · rintro ⟨hpart, hmin⟩
    exact ⟨hpart, fun assign' hpart' ↦
      (pieceVariance_le_iff_pieceSquareSum_le hL hpart.assign_mem hpart'.assign_mem).mp
        (hmin assign' hpart')⟩
  · rintro ⟨hpart, hmin⟩
    exact ⟨hpart, fun assign' hpart' ↦
      (pieceVariance_le_iff_pieceSquareSum_le hL hpart.assign_mem hpart'.assign_mem).mpr
        (hmin assign' hpart')⟩

end VarianceSquareSum

/-! ### Neighborhood Kernel Dominators and Compact Neighborhood Kernel (`def:compact-nbr-knl`) -/

section CompactKernel

variable {V : Type*}

/-- Directed path in the neighborhood kernel `H` (`def:nbr-knl`). -/
inductive KernelReach (G : SimpleGraph V) (L : Finset V) : V → V → Prop
  /-- Zero-length path from a vertex to itself. -/
  | refl (x : V) : KernelReach G L x x
  /-- Prepend a kernel arc `(x, y)` to a kernel path `y ⇝ z`. -/
  | step {x y z : V} (hadj : neighborhoodKernelAdj G L x y) (hrest : KernelReach G L y z) :
      KernelReach G L x z

/-- Directed path in the neighborhood kernel `H` avoiding a vertex `u`. -/
inductive KernelReachAvoid (G : SimpleGraph V) (L : Finset V) (u : V) : V → V → Prop
  /-- Zero-length path at `x ≠ u`. -/
  | refl {x : V} (hx : x ≠ u) : KernelReachAvoid G L u x x
  /-- Prepend a kernel arc `(x, y)` with `x ≠ u` to a `u`-avoiding path `y ⇝ z`. -/
  | step {x y z : V} (hx : x ≠ u) (hadj : neighborhoodKernelAdj G L x y)
      (hrest : KernelReachAvoid G L u y z) : KernelReachAvoid G L u x z

/-- Vertex `u` dominates `w` in the neighborhood kernel `H` iff every directed `H`-path from any
landmark `l ∈ L` to `w` passes through `u`. -/
def KernelDominates (G : SimpleGraph V) (L : Finset V) (u w : V) : Prop :=
  ∀ l ∈ L, ¬ KernelReachAvoid G L u l w

/-- Two vertices `v` and `w` are forced into the same landmark piece in every valid neighborhood
partitioning of `(G, L)`. -/
def SameLandmark [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L : Finset V)
    (v w : V) : Prop :=
  ∀ assign : V → V, IsNeighborhoodPartition G L assign → assign v = assign w

/-- Transitivity of `KernelReach`. -/
theorem KernelReach.trans {G : SimpleGraph V} {L : Finset V} {x y z : V}
    (h1 : KernelReach G L x y) (h2 : KernelReach G L y z) : KernelReach G L x z := by
  induction h1 with
  | refl => exact h2
  | step hadj _ ih => exact .step hadj (ih h2)

/-- Distance monotonicity along a kernel path. -/
theorem KernelReach.natDist_le {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    {x y : V} (h : KernelReach G L x y) :
    natDistToLandmarks G L x ≤ natDistToLandmarks G L y := by
  induction h with
  | refl => exact le_rfl
  | step hadj _ ih =>
    have hstep := neighborhoodKernelAdj_natDist hL hadj
    omega

/-- Equal landmark distances along a kernel path force identical endpoints. -/
theorem KernelReach.eq_of_natDist_eq {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    {x y : V} (h : KernelReach G L x y)
    (heq : natDistToLandmarks G L x = natDistToLandmarks G L y) : x = y := by
  cases h with
  | refl => rfl
  | step hadj hrest =>
    have h1 := neighborhoodKernelAdj_natDist hL hadj
    have h2 := hrest.natDist_le hL
    omega

/-- Every vertex is reachable in `H` from some landmark in `L`. -/
theorem exists_landmark_kernelReach {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (v : V) : ∃ l ∈ L, KernelReach G L l v := by
  suffices h : ∀ d : ℕ, ∀ x : V, natDistToLandmarks G L x = d →
      ∃ l ∈ L, KernelReach G L l x from
    h (natDistToLandmarks G L v) v rfl
  intro d
  induction d with
  | zero =>
    intro x hx
    exact ⟨x, (natDistToLandmarks_eq_zero_iff hL).mp hx, .refl x⟩
  | succ k ih =>
    intro x hx
    have hx_notL : x ∉ L := fun hmem ↦ by
      have := (natDistToLandmarks_eq_zero_iff hL).mpr hmem; omega
    obtain ⟨w, hkw⟩ := exists_neighborhoodKernelAdj_of_notMem hL hx_notL
    have hdw : natDistToLandmarks G L w = k := by
      have := neighborhoodKernelAdj_natDist hL hkw; omega
    obtain ⟨l, hlL, hlw⟩ := ih w hdw
    exact ⟨l, hlL, hlw.trans (.step hkw (.refl x))⟩

/-- A landmark `l ∈ L` reaches `v` in `H` iff `G.edist v l = distToLandmarks G L v`. -/
theorem kernelReach_iff_edist_eq_distToLandmarks {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) {l : V} (hl : l ∈ L) (v : V) :
    KernelReach G L l v ↔ G.edist v l = distToLandmarks G L v := by
  constructor
  · intro h
    have hle : G.edist v l ≤ distToLandmarks G L v := by
      have haux : ∀ {a b : V}, KernelReach G L a b →
          G.edist a b ≤ (natDistToLandmarks G L b - natDistToLandmarks G L a : ℕ) := by
        intro a b hab
        induction hab with
        | refl => simp
        | @step p q r hpq hqr ih2 =>
          have h1 := neighborhoodKernelAdj_natDist hL hpq
          have h2 := hqr.natDist_le hL
          have hadj_pq : G.Adj p q := (neighborhoodKernelAdj_iff.mp hpq).1
          calc G.edist p r ≤ G.edist q r + 1 := hadj_pq.edist_le_edist_add_one r
            _ ≤ ((natDistToLandmarks G L r - natDistToLandmarks G L q : ℕ) : ℕ∞) + 1 :=
              add_le_add ih2 le_rfl
            _ = ((natDistToLandmarks G L r - natDistToLandmarks G L p : ℕ) : ℕ∞) := by
              norm_cast; omega
      have hfull := haux h
      have hxl : natDistToLandmarks G L l = 0 := (natDistToLandmarks_eq_zero_iff hL).mpr hl
      rw [hxl, Nat.sub_zero, coe_natDistToLandmarks hL v] at hfull
      rwa [SimpleGraph.edist_comm]
    exact le_antisymm hle (distToLandmarks_le_edist hl)
  · intro hed
    suffices h : ∀ d : ℕ, ∀ x : V, natDistToLandmarks G L x = d →
        G.edist x l = distToLandmarks G L x → KernelReach G L l x from
      h (natDistToLandmarks G L v) v rfl hed
    intro d
    induction d with
    | zero =>
      intro x hdx hxed
      rw [← coe_natDistToLandmarks hL x, hdx, Nat.cast_zero] at hxed
      obtain rfl := SimpleGraph.edist_eq_zero_iff.mp hxed
      exact .refl x
    | succ k ih =>
      intro x hdx hxed
      have hxl : G.edist l x = (k : ℕ∞) + 1 := by
        rw [SimpleGraph.edist_comm, hxed, ← coe_natDistToLandmarks hL x, hdx]; push_cast; rfl
      obtain ⟨w, hwx, hdw⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hxl
      have hdwL : distToLandmarks G L w ≤ k := by
        calc distToLandmarks G L w ≤ G.edist w l := distToLandmarks_le_edist hl
          _ = G.edist l w := SimpleGraph.edist_comm
          _ = k := hdw
      have htri : distToLandmarks G L x ≤ distToLandmarks G L w + 1 :=
        distToLandmarks_le_add_one_of_adj hwx.symm
      have hdxE : distToLandmarks G L x = (k : ℕ∞) + 1 := by
        rw [← coe_natDistToLandmarks hL x, hdx]; push_cast; rfl
      have hwk : distToLandmarks G L w = k := by
        apply le_antisymm hdwL
        rw [hdxE] at htri
        rw [← coe_natDistToLandmarks hL w] at htri ⊢
        exact_mod_cast Nat.succ_le_succ_iff.mp (by exact_mod_cast htri)
      have hdw_nat : natDistToLandmarks G L w = k := by
        have := coe_natDistToLandmarks hL w
        rw [hwk] at this
        exact_mod_cast this
      have hwed : G.edist w l = distToLandmarks G L w := by
        rw [SimpleGraph.edist_comm, hdw, hwk]
      exact (ih w hdw_nat hwed).trans
        (.step (neighborhoodKernelAdj_iff.mpr ⟨hwx, by rw [hwk, hdxE]⟩) (.refl x))

private theorem KernelReachAvoid.ne_end {G : SimpleGraph V} {L : Finset V} {u x y : V}
    (h : KernelReachAvoid G L u x y) : y ≠ u := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

private theorem KernelReachAvoid.trans {G : SimpleGraph V} {L : Finset V} {u x y z : V}
    (h1 : KernelReachAvoid G L u x y) (h2 : KernelReachAvoid G L u y z) :
    KernelReachAvoid G L u x z := by
  induction h1 with
  | refl => exact h2
  | step hx hadj _ ih => exact .step hx hadj (ih h2)

private theorem KernelReachAvoid.to_kernelReach {G : SimpleGraph V} {L : Finset V} {u x y : V}
    (h : KernelReachAvoid G L u x y) : KernelReach G L x y := by
  induction h with
  | refl => exact .refl _
  | step _ hadj _ ih => exact .step hadj ih

private theorem KernelReach.to_avoid_of_natDist_lt {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) {u x y : V} (h : KernelReach G L x y)
    (hlt : natDistToLandmarks G L u < natDistToLandmarks G L x) :
    KernelReachAvoid G L u x y := by
  induction h with
  | refl => exact .refl (fun hEq ↦ by rw [hEq] at hlt; omega)
  | step hadj _ ih =>
    have hstep := neighborhoodKernelAdj_natDist hL hadj
    exact .step (fun hEq ↦ by rw [hEq] at hlt; omega) hadj (ih (by omega))

private theorem KernelReach.to_avoid_of_natDist_le_ne {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) {u x y : V} (h : KernelReach G L x y)
    (hle : natDistToLandmarks G L u ≤ natDistToLandmarks G L x) (hne : x ≠ u) :
    KernelReachAvoid G L u x y := by
  cases h with
  | refl => exact .refl hne
  | step hadj hrest =>
    have hstep := neighborhoodKernelAdj_natDist hL hadj
    exact .step hne hadj (hrest.to_avoid_of_natDist_lt hL (by omega))

private theorem KernelReachAvoid.split_or_avoid {G : SimpleGraph V} {L : Finset V} {u v x y : V}
    (h : KernelReachAvoid G L u x y) :
    KernelReachAvoid G L v x y ∨ KernelReachAvoid G L u x v := by
  induction h with
  | @refl x hx =>
    by_cases hxv : x = v
    · subst hxv; exact Or.inr (.refl hx)
    · exact Or.inl (.refl hxv)
  | @step x y z hx hadj _ ih =>
    by_cases hxv : x = v
    · subst hxv; exact Or.inr (.refl hx)
    · rcases ih with h1 | h2
      · exact Or.inl (.step hxv hadj h1)
      · exact Or.inr (.step hx hadj h2)

/-- Every vertex dominates itself. -/
theorem KernelDominates.refl (G : SimpleGraph V) (L : Finset V) (w : V) :
    KernelDominates G L w w :=
  fun _ _ h ↦ h.ne_end rfl

/-- Dominance is transitive. -/
theorem KernelDominates.trans {G : SimpleGraph V} {L : Finset V} {u v w : V}
    (huv : KernelDominates G L u v) (hvw : KernelDominates G L v w) :
    KernelDominates G L u w := by
  intro l hl hluw
  rcases hluw.split_or_avoid (v := v) with hvw' | huv'
  · exact hvw l hl hvw'
  · exact huv l hl huv'

/-- If `u` dominates `w`, there is a kernel path from `u` to `w`. -/
theorem KernelDominates.kernelReach {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    {u w : V} (h : KernelDominates G L u w) : KernelReach G L u w := by
  obtain ⟨l, hl, hlw⟩ := exists_landmark_kernelReach hL w
  have haux : ∀ {x y : V}, KernelReach G L x y →
      KernelReachAvoid G L u x y ∨ KernelReach G L u y := by
    intro x y hxy
    induction hxy with
    | refl x =>
      by_cases hxu : x = u
      · subst hxu; exact Or.inr (.refl x)
      · exact Or.inl (.refl hxu)
    | @step x y z hadj hrest ih =>
      by_cases hxu : x = u
      · subst hxu; exact Or.inr (.step hadj hrest)
      · rcases ih with h1 | h2
        · exact Or.inl (.step hxu hadj h1)
        · exact Or.inr h2
  rcases haux hlw with havoid | hreach
  · exact absurd havoid (h l hl)
  · exact hreach

/-- Dominance implies nondecreasing distance to `L`. -/
theorem KernelDominates.natDist_le {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    {u w : V} (h : KernelDominates G L u w) :
    natDistToLandmarks G L u ≤ natDistToLandmarks G L w :=
  (h.kernelReach hL).natDist_le hL

/-- Dominance is antisymmetric. -/
theorem KernelDominates.antisymm {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    {u w : V} (h1 : KernelDominates G L u w) (h2 : KernelDominates G L w u) : u = w :=
  (h1.kernelReach hL).eq_of_natDist_eq hL (le_antisymm (h1.natDist_le hL) (h2.natDist_le hL))

/-- Dominators of a common vertex `w` form a chain ordered by `natDistToLandmarks`. -/
theorem KernelDominates.of_common_target {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    {u₁ u₂ w : V} (h1 : KernelDominates G L u₁ w) (h2 : KernelDominates G L u₂ w)
    (hle : natDistToLandmarks G L u₁ ≤ natDistToLandmarks G L u₂) :
    KernelDominates G L u₁ u₂ := by
  by_cases heq : u₁ = u₂
  · subst heq; exact .refl G L u₁
  · intro l hl havoid
    have hu₂w : KernelReach G L u₂ w := h2.kernelReach hL
    have hu₂w_avoid : KernelReachAvoid G L u₁ u₂ w :=
      hu₂w.to_avoid_of_natDist_le_ne hL hle (Ne.symm heq)
    exact h1 l hl (havoid.trans hu₂w_avoid)

/-- If `u` dominates every in-neighbor of a non-landmark `w`, then `u` dominates `w`. -/
theorem KernelDominates.of_forall_inNeighbors {G : SimpleGraph V} {L : Finset V} {u w : V}
    (hw : w ∉ L) (hall : ∀ x, neighborhoodKernelAdj G L x w → KernelDominates G L u x) :
    KernelDominates G L u w := by
  intro l hl hluw
  have haux : ∀ {a b : V}, KernelReachAvoid G L u a b → a ≠ b →
      ∃ x, KernelReachAvoid G L u a x ∧ neighborhoodKernelAdj G L x b := by
    intro a b hab
    induction hab with
    | refl => intro hne; exact absurd rfl hne
    | @step a c b ha hac hcb ih =>
      intro _
      by_cases hcb_eq : c = b
      · subst hcb_eq; exact ⟨a, .refl ha, hac⟩
      · obtain ⟨x, hcx, hxb⟩ := ih hcb_eq
        exact ⟨x, .step ha hac hcx, hxb⟩
  have hne : l ≠ w := fun h ↦ hw (h ▸ hl)
  obtain ⟨x, hlx, hxw⟩ := haux hluw hne
  exact hall x hxw l hl hlx

/-- Every valid neighborhood partitioning assigns `w` the same landmark as every dominator of `w`.
-/
theorem IsNeighborhoodPartition.assign_eq_of_dominates [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L) {assign : V → V}
    (hpart : IsNeighborhoodPartition G L assign) {u w : V} (hdom : KernelDominates G L u w) :
    assign u = assign w := by
  have hpath : ∀ d : ℕ, ∀ x : V, natDistToLandmarks G L x = d →
      (assign u = assign x) ∨ ∃ l ∈ L, KernelReachAvoid G L u l x := by
    intro d
    induction d with
    | zero =>
      intro x hx
      have hxL : x ∈ L := (natDistToLandmarks_eq_zero_iff hL).mp hx
      by_cases hxu : x = u
      · subst hxu; exact Or.inl rfl
      · exact Or.inr ⟨x, hxL, .refl hxu⟩
    | succ k ih =>
      intro x hx
      by_cases hxu : x = u
      · subst hxu; exact Or.inl rfl
      · have hx_notL : x ∉ L := fun h ↦ by
          have := (natDistToLandmarks_eq_zero_iff hL).mpr h; omega
        obtain ⟨y, hyx, hy_eq⟩ :=
          ((isNeighborhoodPartition_iff_kernelInNeighbor hL).mp hpart).2.2 x hx_notL
        have hdy : natDistToLandmarks G L y = k := by
          have := neighborhoodKernelAdj_natDist hL hyx; omega
        rcases ih y hdy with heq | ⟨l, hlL, hly⟩
        · exact Or.inl (heq.trans hy_eq)
        · exact Or.inr ⟨l, hlL, hly.trans (.step hly.ne_end hyx (.refl hxu))⟩
  rcases hpath (natDistToLandmarks G L w) w rfl with heq | ⟨l, hl, havoid⟩
  · exact heq
  · exact absurd havoid (hdom l hl)

/-- Two vertices with no common dominator in `H` admit vertex-disjoint kernel paths from `L`. -/
private theorem exists_disjoint_kernelPaths_of_no_common_dominator [Finite V]
    {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L) :
    ∀ {r₁ r₂ : V}, (¬ ∃ c, KernelDominates G L c r₁ ∧ KernelDominates G L c r₂) →
      ∃ (l₁ l₂ : V) (P₁ P₂ : Finset V),
        l₁ ∈ L ∧ l₂ ∈ L ∧ l₁ ∈ P₁ ∧ l₂ ∈ P₂ ∧ r₁ ∈ P₁ ∧ r₂ ∈ P₂ ∧
        Disjoint P₁ P₂ ∧
        (∀ x ∈ P₁, natDistToLandmarks G L x ≤ natDistToLandmarks G L r₁) ∧
        (∀ x ∈ P₂, natDistToLandmarks G L x ≤ natDistToLandmarks G L r₂) ∧
        (∀ x ∈ P₁, x ≠ l₁ → ∃ y ∈ P₁, neighborhoodKernelAdj G L y x) ∧
        (∀ x ∈ P₂, x ≠ l₂ → ∃ y ∈ P₂, neighborhoodKernelAdj G L y x) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ m : ℕ, ∀ r₁ r₂ : V,
      natDistToLandmarks G L r₁ + natDistToLandmarks G L r₂ ≤ m →
      (¬ ∃ c, KernelDominates G L c r₁ ∧ KernelDominates G L c r₂) →
      ∃ (l₁ l₂ : V) (P₁ P₂ : Finset V),
        l₁ ∈ L ∧ l₂ ∈ L ∧ l₁ ∈ P₁ ∧ l₂ ∈ P₂ ∧ r₁ ∈ P₁ ∧ r₂ ∈ P₂ ∧
        Disjoint P₁ P₂ ∧
        (∀ x ∈ P₁, natDistToLandmarks G L x ≤ natDistToLandmarks G L r₁) ∧
        (∀ x ∈ P₂, natDistToLandmarks G L x ≤ natDistToLandmarks G L r₂) ∧
        (∀ x ∈ P₁, x ≠ l₁ → ∃ y ∈ P₁, neighborhoodKernelAdj G L y x) ∧
        (∀ x ∈ P₂, x ≠ l₂ → ∃ y ∈ P₂, neighborhoodKernelAdj G L y x) from
    fun {r₁ r₂} hno ↦ h _ r₁ r₂ le_rfl hno
  intro m
  induction m with
  | zero =>
    intro r₁ r₂ hsum hno
    have hr₁L : r₁ ∈ L := (natDistToLandmarks_eq_zero_iff hL).mp (by omega)
    have hr₂L : r₂ ∈ L := (natDistToLandmarks_eq_zero_iff hL).mp (by omega)
    have hne : r₁ ≠ r₂ := fun hEq ↦ hno ⟨r₁, .refl G L r₁, hEq ▸ .refl G L r₁⟩
    refine ⟨r₁, r₂, {r₁}, {r₂}, hr₁L, hr₂L, by simp, by simp, by simp, by simp,
      Finset.disjoint_singleton.mpr hne,
      by simp, by simp,
      fun x hx hne' ↦ absurd (Finset.mem_singleton.mp hx) hne',
      fun x hx hne' ↦ absurd (Finset.mem_singleton.mp hx) hne'⟩
  | succ m ih =>
    have hstep : ∀ r₁ r₂ : V,
        natDistToLandmarks G L r₁ ≤ natDistToLandmarks G L r₂ →
        natDistToLandmarks G L r₁ + natDistToLandmarks G L r₂ ≤ m + 1 →
        (¬ ∃ c, KernelDominates G L c r₁ ∧ KernelDominates G L c r₂) →
        ∃ (l₁ l₂ : V) (P₁ P₂ : Finset V),
          l₁ ∈ L ∧ l₂ ∈ L ∧ l₁ ∈ P₁ ∧ l₂ ∈ P₂ ∧ r₁ ∈ P₁ ∧ r₂ ∈ P₂ ∧
          Disjoint P₁ P₂ ∧
          (∀ x ∈ P₁, natDistToLandmarks G L x ≤ natDistToLandmarks G L r₁) ∧
          (∀ x ∈ P₂, natDistToLandmarks G L x ≤ natDistToLandmarks G L r₂) ∧
          (∀ x ∈ P₁, x ≠ l₁ → ∃ y ∈ P₁, neighborhoodKernelAdj G L y x) ∧
          (∀ x ∈ P₂, x ≠ l₂ → ∃ y ∈ P₂, neighborhoodKernelAdj G L y x) := by
      intro r₁ r₂ hle hsum hno
      have hne : r₁ ≠ r₂ := fun hEq ↦ hno ⟨r₁, .refl G L r₁, hEq ▸ .refl G L r₁⟩
      by_cases hr₂L : r₂ ∈ L
      · have hd2 : natDistToLandmarks G L r₂ = 0 := (natDistToLandmarks_eq_zero_iff hL).mpr hr₂L
        have hr₁L : r₁ ∈ L := (natDistToLandmarks_eq_zero_iff hL).mp (by omega)
        refine ⟨r₁, r₂, {r₁}, {r₂}, hr₁L, hr₂L, by simp, by simp, by simp, by simp,
          Finset.disjoint_singleton.mpr hne, by simp, by simp,
          fun x hx h ↦ absurd (Finset.mem_singleton.mp hx) h,
          fun x hx h ↦ absurd (Finset.mem_singleton.mp hx) h⟩
      · have hex_w : ∃ w, neighborhoodKernelAdj G L w r₂ ∧
            ¬ ∃ c, KernelDominates G L c r₁ ∧ KernelDominates G L c w := by
          by_contra hall
          push Not at hall
          let C : Finset V := Finset.univ.filter fun c ↦
            KernelDominates G L c r₁ ∧
              ∃ w, neighborhoodKernelAdj G L w r₂ ∧ KernelDominates G L c w
          obtain ⟨w₀, hw₀⟩ := exists_neighborhoodKernelAdj_of_notMem hL hr₂L
          obtain ⟨c₀, hc₀1, hc₀w⟩ := hall w₀ hw₀
          have hCne : C.Nonempty :=
            ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀1, w₀, hw₀, hc₀w⟩⟩
          obtain ⟨cStar, hcStar_mem, hcStar_min⟩ :=
            C.exists_min_image (natDistToLandmarks G L) hCne
          have hcStar1 : KernelDominates G L cStar r₁ := (Finset.mem_filter.mp hcStar_mem).2.1
          have hcStar2 : KernelDominates G L cStar r₂ := by
            refine KernelDominates.of_forall_inNeighbors hr₂L fun w hw ↦ ?_
            obtain ⟨cw, hcw1, hcww⟩ := hall w hw
            have hcwC : cw ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw1, w, hw, hcww⟩
            have hcle : natDistToLandmarks G L cStar ≤ natDistToLandmarks G L cw :=
              hcStar_min cw hcwC
            exact (KernelDominates.of_common_target hL hcStar1 hcw1 hcle).trans hcww
          exact hno ⟨cStar, hcStar1, hcStar2⟩
        obtain ⟨w, hwr₂, hnow⟩ := hex_w
        have hdw : natDistToLandmarks G L w + 1 = natDistToLandmarks G L r₂ :=
          neighborhoodKernelAdj_natDist hL hwr₂
        obtain ⟨l₁, l₂, P₁, P₂, hl₁, hl₂, hl₁P, hl₂P, hr₁P, hwP, hdisj,
            hdP₁, hdP₂, hpred₁, hpred₂⟩ := ih r₁ w (by omega) hnow
        let P₁' : Finset V :=
          insert r₁ (P₁.filter fun x ↦ natDistToLandmarks G L x < natDistToLandmarks G L r₁)
        have hP₁'_sub : P₁' ⊆ P₁ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxf
          · exact hr₁P
          · exact (Finset.mem_filter.mp hxf).1
        have hr₂_not_P₁' : r₂ ∉ P₁' := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with hEq | hxf
          · exact hne hEq.symm
          · have := (Finset.mem_filter.mp hxf).2; omega
        have hl₁_P₁' : l₁ ∈ P₁' := by
          by_cases heq : l₁ = r₁
          · rw [heq]; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hl₁P, ?_⟩)
            have hdl₁ : natDistToLandmarks G L l₁ = 0 :=
              (natDistToLandmarks_eq_zero_iff hL).mpr hl₁
            have hdr₁_pos : 0 < natDistToLandmarks G L r₁ := by
              by_contra h0
              have hr₁L : r₁ ∈ L := (natDistToLandmarks_eq_zero_iff hL).mp (by omega)
              obtain ⟨y, _, hyx⟩ := hpred₁ r₁ hr₁P (Ne.symm heq)
              have := neighborhoodKernelAdj_natDist hL hyx
              have := (natDistToLandmarks_eq_zero_iff hL).mpr hr₁L
              omega
            omega
        refine ⟨l₁, l₂, P₁', insert r₂ P₂, hl₁, hl₂, hl₁_P₁', Finset.mem_insert_of_mem hl₂P,
          Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_insert_right]
          exact ⟨hr₂_not_P₁', hdisj.mono_left hP₁'_sub⟩
        · intro x hx; exact hdP₁ x (hP₁'_sub hx)
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxP₂
          · exact le_rfl
          · have := hdP₂ x hxP₂; omega
        · intro x hx hxne
          obtain ⟨y, hyP, hyx⟩ := hpred₁ x (hP₁'_sub hx) hxne
          have hstep_y := neighborhoodKernelAdj_natDist hL hyx
          have hdx := hdP₁ x (hP₁'_sub hx)
          exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyP, by omega⟩), hyx⟩
        · intro x hx hxne
          rcases Finset.mem_insert.mp hx with rfl | hxP₂
          · exact ⟨w, Finset.mem_insert_of_mem hwP, hwr₂⟩
          · obtain ⟨y, hyP, hyx⟩ := hpred₂ x hxP₂ hxne
            exact ⟨y, Finset.mem_insert_of_mem hyP, hyx⟩
    intro r₁ r₂ hsum hno
    rcases le_total (natDistToLandmarks G L r₁) (natDistToLandmarks G L r₂) with hle | hge
    · exact hstep r₁ r₂ hle hsum hno
    · obtain ⟨l₂, l₁, P₂, P₁, hl₂, hl₁, hl₂P, hl₁P, hr₂P, hr₁P, hdisj, hd₂, hd₁, hp₂, hp₁⟩ :=
        hstep r₂ r₁ hge (by omega) (fun ⟨c, h1, h2⟩ ↦ hno ⟨c, h2, h1⟩)
      exact ⟨l₁, l₂, P₁, P₂, hl₁, hl₂, hl₁P, hl₂P, hr₁P, hr₂P, hdisj.symm, hd₁, hd₂, hp₁, hp₂⟩

private theorem exists_partition_separating_of_no_common_dominator [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L) {r₁ r₂ : V}
    (hno : ¬ ∃ c, KernelDominates G L c r₁ ∧ KernelDominates G L c r₂) :
    ∃ assign : V → V, IsNeighborhoodPartition G L assign ∧ assign r₁ ≠ assign r₂ := by
  classical
  obtain ⟨l₁, l₂, P₁, P₂, hl₁, hl₂, hl₁P, hl₂P, hr₁P, hr₂P, hdisj, _, _, hpred₁, hpred₂⟩ :=
    exists_disjoint_kernelPaths_of_no_common_dominator hL hno
  have hl_ne : l₁ ≠ l₂ := fun hEq ↦ Finset.disjoint_left.mp hdisj hl₁P (hEq ▸ hl₂P)
  have hex : ∀ d : ℕ, ∃ f : {v : V // natDistToLandmarks G L v ≤ d} → V,
      (∀ x, f x ∈ L) ∧
      (∀ x, x.1 ∈ L → f x = x.1) ∧
      (∀ x, x.1 ∈ P₁ → f x = l₁) ∧
      (∀ x, x.1 ∈ P₂ → f x = l₂) ∧
      (∀ x, x.1 ∉ L → ∃ (w : V) (hw : natDistToLandmarks G L w ≤ d),
        neighborhoodKernelAdj G L w x.1 ∧ f ⟨w, hw⟩ = f x) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun x ↦ x.1,
        fun x ↦ (natDistToLandmarks_eq_zero_iff hL).mp (Nat.le_zero.mp x.2),
        fun _ _ ↦ rfl, ?_, ?_,
        fun x hx ↦ absurd ((natDistToLandmarks_eq_zero_iff hL).mp (Nat.le_zero.mp x.2)) hx⟩
      · intro x hxP
        by_contra hne
        obtain ⟨_, _, hyx⟩ := hpred₁ x.1 hxP hne
        have := neighborhoodKernelAdj_natDist hL hyx; have := x.2; omega
      · intro x hxP
        by_contra hne
        obtain ⟨_, _, hyx⟩ := hpred₂ x.1 hxP hne
        have := neighborhoodKernelAdj_natDist hL hyx; have := x.2; omega
    | succ d ih =>
      obtain ⟨f, hmap, hfix, hP₁, hP₂, hpred⟩ := ih
      let g : {v : V // natDistToLandmarks G L v ≤ d + 1} → V := fun x ↦
        if hxd : natDistToLandmarks G L x.1 ≤ d then f ⟨x.1, hxd⟩
        else if x.1 ∈ P₁ then l₁
        else if x.1 ∈ P₂ then l₂
        else
          have hx_notL : x.1 ∉ L := fun hxL ↦
            hxd ((natDistToLandmarks_eq_zero_iff hL).mpr hxL ▸ Nat.zero_le d)
          have hspec := Classical.choose_spec (exists_neighborhoodKernelAdj_of_notMem hL hx_notL)
          have hwd : natDistToLandmarks G L
              (Classical.choose (exists_neighborhoodKernelAdj_of_notMem hL hx_notL)) ≤ d := by
            have := neighborhoodKernelAdj_natDist hL hspec; have := x.2; omega
          f ⟨Classical.choose (exists_neighborhoodKernelAdj_of_notMem hL hx_notL), hwd⟩
      refine ⟨g, fun x ↦ ?_, fun x hxL ↦ ?_, fun x hxP ↦ ?_, fun x hxP ↦ ?_, fun x hx_notL ↦ ?_⟩
      · dsimp only [g]; split_ifs <;> first | exact hmap _ | exact hl₁ | exact hl₂
      · have hx0 : natDistToLandmarks G L x.1 ≤ d :=
          (natDistToLandmarks_eq_zero_iff hL).mpr hxL ▸ Nat.zero_le d
        simp only [g, hx0, ↓reduceDIte]
        exact hfix ⟨x.1, hx0⟩ hxL
      · dsimp only [g]
        split_ifs with hxd
        · exact hP₁ ⟨x.1, hxd⟩ hxP
        · rfl
      · dsimp only [g]
        split_ifs with hxd hxP₁
        · exact hP₂ ⟨x.1, hxd⟩ hxP
        · exact absurd hxP (Finset.disjoint_left.mp hdisj hxP₁)
        · rfl
      · by_cases hxd : natDistToLandmarks G L x.1 ≤ d
        · obtain ⟨w, hwd, hkw, hfw⟩ := hpred ⟨x.1, hxd⟩ hx_notL
          refine ⟨w, Nat.le_succ_of_le hwd, hkw, ?_⟩
          simp only [g, hwd, hxd, ↓reduceDIte, hfw]
        · by_cases hxP₁ : x.1 ∈ P₁
          · have hne : x.1 ≠ l₁ := fun hEq ↦ hx_notL (hEq ▸ hl₁)
            obtain ⟨y, hyP, hyx⟩ := hpred₁ x.1 hxP₁ hne
            have hyd : natDistToLandmarks G L y ≤ d := by
              have := neighborhoodKernelAdj_natDist hL hyx; have := x.2; omega
            refine ⟨y, Nat.le_succ_of_le hyd, hyx, ?_⟩
            simp only [g, hyd, hxd, hxP₁, ↓reduceDIte, ↓reduceIte]
            exact hP₁ ⟨y, hyd⟩ hyP
          · by_cases hxP₂ : x.1 ∈ P₂
            · have hne : x.1 ≠ l₂ := fun hEq ↦ hx_notL (hEq ▸ hl₂)
              obtain ⟨y, hyP, hyx⟩ := hpred₂ x.1 hxP₂ hne
              have hyd : natDistToLandmarks G L y ≤ d := by
                have := neighborhoodKernelAdj_natDist hL hyx; have := x.2; omega
              refine ⟨y, Nat.le_succ_of_le hyd, hyx, ?_⟩
              simp only [g, hyd, hxd, hxP₁, hxP₂, ↓reduceDIte, ↓reduceIte]
              exact hP₂ ⟨y, hyd⟩ hyP
            · have hspec :=
                Classical.choose_spec (exists_neighborhoodKernelAdj_of_notMem hL hx_notL)
              have hwd : natDistToLandmarks G L
                  (Classical.choose (exists_neighborhoodKernelAdj_of_notMem hL hx_notL)) ≤ d := by
                have := neighborhoodKernelAdj_natDist hL hspec; have := x.2; omega
              refine ⟨Classical.choose (exists_neighborhoodKernelAdj_of_notMem hL hx_notL),
                Nat.le_succ_of_le hwd, hspec, ?_⟩
              simp only [g, hwd, hxd, hxP₁, hxP₂, ↓reduceDIte, ↓reduceIte]
  obtain ⟨f, hmap, hfix, hP₁, hP₂, hpred⟩ := hex (maxDistToLandmarks G L)
  refine ⟨fun v ↦ f ⟨v, natDistToLandmarks_le_maxDist G L v⟩,
    (isNeighborhoodPartition_iff_kernelInNeighbor hL).mpr
      ⟨fun v ↦ hmap ⟨v, _⟩, fun u hu ↦ hfix ⟨u, _⟩ hu, fun v hv ↦ ?_⟩, ?_⟩
  · obtain ⟨w, _, hkw, hfw⟩ := hpred ⟨v, natDistToLandmarks_le_maxDist G L v⟩ hv
    exact ⟨w, hkw, hfw⟩
  · dsimp only
    rw [hP₁ ⟨r₁, natDistToLandmarks_le_maxDist G L r₁⟩ hr₁P,
      hP₂ ⟨r₂, natDistToLandmarks_le_maxDist G L r₂⟩ hr₂P]
    exact hl_ne

/-- The unique highest (closest-to-`L`) dominator of `w` in the neighborhood kernel `H`. -/
noncomputable def topDominator [Fintype V] (G : SimpleGraph V) (L : Finset V) (w : V) : V := by
  classical
  have hne : (Finset.univ.filter fun u ↦ KernelDominates G L u w).Nonempty :=
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, .refl G L w⟩⟩
  exact Classical.choose (Finset.exists_min_image _ (natDistToLandmarks G L) hne)

/-- `topDominator G L w` dominates `w`. -/
theorem topDominator_dominates [Fintype V] (G : SimpleGraph V) (L : Finset V) (w : V) :
    KernelDominates G L (topDominator G L w) w := by
  classical
  have hne : (Finset.univ.filter fun u ↦ KernelDominates G L u w).Nonempty :=
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, .refl G L w⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_min_image _ (natDistToLandmarks G L) hne)
  exact (Finset.mem_filter.mp hspec.1).2

/-- `topDominator G L w` minimizes `natDistToLandmarks` among all dominators of `w`. -/
theorem topDominator_natDist_le [Fintype V] {G : SimpleGraph V} {L : Finset V} {u w : V}
    (hdom : KernelDominates G L u w) :
    natDistToLandmarks G L (topDominator G L w) ≤ natDistToLandmarks G L u := by
  classical
  have hne : (Finset.univ.filter fun u ↦ KernelDominates G L u w).Nonempty :=
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, .refl G L w⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_min_image _ (natDistToLandmarks G L) hne)
  exact hspec.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdom⟩)

/-- `topDominator G L w` dominates every dominator of `w`. -/
theorem topDominator_dominates_of_dominates [Fintype V] {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) {u w : V} (hdom : KernelDominates G L u w) :
    KernelDominates G L (topDominator G L w) u :=
  KernelDominates.of_common_target hL (topDominator_dominates G L w) hdom
    (topDominator_natDist_le hdom)

/-- `topDominator G L` is idempotent. -/
theorem topDominator_idem [Fintype V] {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (w : V) : topDominator G L (topDominator G L w) = topDominator G L w := by
  set r := topDominator G L w
  have h1 : KernelDominates G L (topDominator G L r) r := topDominator_dominates G L r
  have h2 : KernelDominates G L (topDominator G L r) w := h1.trans (topDominator_dominates G L w)
  have h3 : KernelDominates G L r (topDominator G L r) := topDominator_dominates_of_dominates hL h2
  exact h1.antisymm hL h3

/-- Landmarks are fixed by `topDominator`. -/
theorem topDominator_of_mem [Fintype V] {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    {u : V} (hu : u ∈ L) : topDominator G L u = u := by
  have h1 := topDominator_dominates G L u
  have h2 : natDistToLandmarks G L (topDominator G L u) ≤ natDistToLandmarks G L u :=
    h1.natDist_le hL
  have h3 : natDistToLandmarks G L u = 0 := (natDistToLandmarks_eq_zero_iff hL).mpr hu
  exact (h1.kernelReach hL).eq_of_natDist_eq hL (by omega)

/-- **Exact characterization of forced same-landmark equivalence**:
two vertices receive the same landmark in every valid neighborhood partitioning iff they share the
same highest dominator in the neighborhood kernel `H`. -/
theorem sameLandmark_iff_topDominator_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L : Finset V} (hL : IsLandmarkSet G L) {v w : V} :
    SameLandmark G L v w ↔ topDominator G L v = topDominator G L w := by
  constructor
  · intro hsame
    by_contra hne
    set r₁ := topDominator G L v
    set r₂ := topDominator G L w
    have hno : ¬ ∃ c, KernelDominates G L c r₁ ∧ KernelDominates G L c r₂ := by
      rintro ⟨c, hc1, hc2⟩
      have hcv : KernelDominates G L c v := hc1.trans (topDominator_dominates G L v)
      have hcw : KernelDominates G L c w := hc2.trans (topDominator_dominates G L w)
      have heq1 : c = r₁ := hc1.antisymm hL (topDominator_dominates_of_dominates hL hcv)
      have heq2 : c = r₂ := hc2.antisymm hL (topDominator_dominates_of_dominates hL hcw)
      exact hne (heq1.symm.trans heq2)
    obtain ⟨assign, hpart, hdiff⟩ := exists_partition_separating_of_no_common_dominator hL hno
    have h1 : assign r₁ = assign v := hpart.assign_eq_of_dominates hL (topDominator_dominates G L v)
    have h2 : assign r₂ = assign w := hpart.assign_eq_of_dominates hL (topDominator_dominates G L w)
    exact hdiff (h1.trans ((hsame assign hpart).trans h2.symm))
  · intro heq assign hpart
    have h1 := hpart.assign_eq_of_dominates hL (topDominator_dominates G L v)
    have h2 := hpart.assign_eq_of_dominates hL (topDominator_dominates G L w)
    rw [← h1, heq, h2]

/-- A **compact neighborhood kernel** `(H_c, φ)` (`def:compact-nbr-knl`, `main.tex:822-839`) for a
graph `G` and landmark set `L`: a set of bag representatives `reps ⊆ V` and bags `bag`
partitioning `V` such that each `u ∈ reps` is closest to `L` in `bag u`, all members of `bag u`
receive the same landmark in every valid neighborhood partitioning, and each bag is maximal subject
to these conditions. -/
@[ext]
structure CompactNeighborhoodKernel [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : Finset V) where
  /-- Representative vertex set `V_c ⊆ V` of the quotient digraph `H_c = H / A`. -/
  reps : Finset V
  /-- Bag map `φ : V → Finset V` (empty outside `reps`). -/
  bag : V → Finset V
  /-- Bags outside `reps` are empty. -/
  bag_eq_empty_of_notMem : ∀ u, u ∉ reps → bag u = ∅
  /-- Every representative belongs to its own bag. -/
  self_mem_bag : ∀ u ∈ reps, u ∈ bag u
  /-- Bags of distinct representatives are pairwise disjoint. -/
  bag_disjoint : ∀ u ∈ reps, ∀ v ∈ reps, u ≠ v → Disjoint (bag u) (bag v)
  /-- The bags cover `V`. -/
  bag_cover : ∀ w : V, ∃ u ∈ reps, w ∈ bag u
  /-- Each representative is closest to `L` among its bag (`main.tex:833-834`). -/
  rep_closest : ∀ u ∈ reps, ∀ w ∈ bag u, distToLandmarks G L u ≤ distToLandmarks G L w
  /-- All bag members receive the same landmark in every valid neighborhood partitioning
  (`main.tex:835-836`). -/
  bag_same_landmark : ∀ u ∈ reps, ∀ w ∈ bag u, SameLandmark G L u w
  /-- Each bag is maximal subject to these conditions (`main.tex:837`). -/
  bag_maximal : ∀ u ∈ reps, ∀ w : V, SameLandmark G L u w → w ∈ bag u

/-- Quotient adjacency `E_c` of a compact neighborhood kernel `H_c = H / A` (`main.tex:825`):
`(v, u) ∈ E_c` iff `v, u ∈ V_c`, `v ≠ u`, and some `x ∈ φ(v)`, `w ∈ φ(u)` satisfy `(x, w) ∈ E(H)`.
-/
def CompactNeighborhoodKernel.quotAdj [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L : Finset V} (K : CompactNeighborhoodKernel G L) (v u : V) : Prop :=
  v ∈ K.reps ∧ u ∈ K.reps ∧ v ≠ u ∧
    ∃ x ∈ K.bag v, ∃ w ∈ K.bag u, neighborhoodKernelAdj G L x w

/-- In-neighbors of `u` in the compact neighborhood kernel `H_c`. -/
noncomputable def CompactNeighborhoodKernel.inNeighbors [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : Finset V} (K : CompactNeighborhoodKernel G L) (u : V) : Finset V := by
  classical
  exact K.reps.filter fun v ↦ K.quotAdj v u

/-- Membership in `K.inNeighbors u`. -/
theorem CompactNeighborhoodKernel.mem_inNeighbors [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L : Finset V} (K : CompactNeighborhoodKernel G L) {u v : V} :
    v ∈ K.inNeighbors u ↔ K.quotAdj v u := by
  classical
  simp only [inNeighbors, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every in-neighbor in `H_c` is a bag representative in `K.reps`. -/
theorem CompactNeighborhoodKernel.inNeighbor_mem_reps [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : Finset V} (K : CompactNeighborhoodKernel G L) {u v : V}
    (hv : v ∈ K.inNeighbors u) : v ∈ K.reps :=
  (K.mem_inNeighbors.mp hv).1

/-- Canonical construction of the compact neighborhood kernel `(H_c, φ)` from `topDominator`. -/
noncomputable def canonicalCompactKernel [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : Finset V) (hL : IsLandmarkSet G L) : CompactNeighborhoodKernel G L := by
  classical
  refine
    { reps := Finset.univ.filter fun u ↦ topDominator G L u = u
      bag := fun u ↦ if topDominator G L u = u then
          Finset.univ.filter fun w ↦ topDominator G L w = u
        else ∅
      bag_eq_empty_of_notMem := fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [hu]
      self_mem_bag := fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp [hu]
      bag_disjoint := fun u hu v hv hne ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [hu, hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
        exact hne (hw1.symm.trans hw2)
      bag_cover := fun w ↦ by
        refine ⟨topDominator G L w, ?_, ?_⟩
        · simp [topDominator_idem hL w]
        · simp [topDominator_idem hL w]
      rep_closest := fun u hu w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [hu, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rw [← coe_natDistToLandmarks hL u, ← coe_natDistToLandmarks hL w, ← hw]
        exact Nat.cast_le.mpr ((topDominator_dominates G L w).natDist_le hL)
      bag_same_landmark := fun u hu w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [hu, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact (sameLandmark_iff_topDominator_eq hL).mpr (hu.trans hw.symm)
      bag_maximal := fun u hu w hsame ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have htop := (sameLandmark_iff_topDominator_eq hL).mp hsame
        simp only [hu, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact htop.symm.trans hu }

/-- **Uniqueness of the compact neighborhood kernel** (`def:compact-nbr-knl`):
every compact neighborhood kernel coincides with `canonicalCompactKernel G L hL`. -/
theorem compactKernel_eq_canonical [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) (K : CompactNeighborhoodKernel G L) :
    K = canonicalCompactKernel G L hL := by
  classical
  have hrep_iff : ∀ u : V, u ∈ K.reps ↔ topDominator G L u = u := by
    intro u
    constructor
    · intro hu
      set r := topDominator G L u
      have hsame : SameLandmark G L u r :=
        (sameLandmark_iff_topDominator_eq hL).mpr (topDominator_idem hL u).symm
      have hr_bag : r ∈ K.bag u := K.bag_maximal u hu r hsame
      have hle1 : distToLandmarks G L u ≤ distToLandmarks G L r := K.rep_closest u hu r hr_bag
      rw [← coe_natDistToLandmarks hL u, ← coe_natDistToLandmarks hL r] at hle1
      have hle1' : natDistToLandmarks G L u ≤ natDistToLandmarks G L r := by exact_mod_cast hle1
      have hdom := topDominator_dominates G L u
      have hle2 : natDistToLandmarks G L r ≤ natDistToLandmarks G L u := hdom.natDist_le hL
      exact (hdom.kernelReach hL).eq_of_natDist_eq hL (le_antisymm hle2 hle1')
    · intro htop
      obtain ⟨r, hr, hu_bag⟩ := K.bag_cover u
      have hsame := K.bag_same_landmark r hr u hu_bag
      have htop_r : topDominator G L r = u :=
        ((sameLandmark_iff_topDominator_eq hL).mp hsame).trans htop
      have hle1 : distToLandmarks G L r ≤ distToLandmarks G L u := K.rep_closest r hr u hu_bag
      rw [← coe_natDistToLandmarks hL r, ← coe_natDistToLandmarks hL u] at hle1
      have hle1' : natDistToLandmarks G L r ≤ natDistToLandmarks G L u := by exact_mod_cast hle1
      have hdom : KernelDominates G L u r := htop_r ▸ topDominator_dominates G L r
      have hle2 : natDistToLandmarks G L u ≤ natDistToLandmarks G L r := hdom.natDist_le hL
      have heq : u = r := (hdom.kernelReach hL).eq_of_natDist_eq hL (le_antisymm hle2 hle1')
      exact heq ▸ hr
  apply CompactNeighborhoodKernel.ext
  · ext u
    rw [hrep_iff]
    simp [canonicalCompactKernel]
  · funext u
    by_cases hu : u ∈ K.reps
    · have htop : topDominator G L u = u := (hrep_iff u).mp hu
      ext w
      simp only [canonicalCompactKernel, htop, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hw
        have hsame := K.bag_same_landmark u hu w hw
        exact ((sameLandmark_iff_topDominator_eq hL).mp hsame).symm.trans htop
      · intro hw
        exact K.bag_maximal u hu w ((sameLandmark_iff_topDominator_eq hL).mpr (htop.trans hw.symm))
    · have hnot : topDominator G L u ≠ u := fun h ↦ hu ((hrep_iff u).mpr h)
      rw [K.bag_eq_empty_of_notMem u hu]
      simp [canonicalCompactKernel, hnot]

/-- Every landmark belongs to `K.reps` (`main.tex:826`). -/
theorem CompactNeighborhoodKernel.landmarks_subset_reps [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (K : CompactNeighborhoodKernel G L) : L ⊆ K.reps := by
  rw [compactKernel_eq_canonical hL K]
  intro u hu
  simp [canonicalCompactKernel, topDominator_of_mem hL hu]

/-- **Key entry-point lemma**: any arc `(x, w)` of `H` entering bag `φ(u)` from outside `φ(u)`
must land directly on the representative `u` (`w = u`). -/
theorem CompactNeighborhoodKernel.entry_eq_rep [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L : Finset V} (hL : IsLandmarkSet G L) (K : CompactNeighborhoodKernel G L)
    {u x w : V} (hu : u ∈ K.reps) (hx : x ∉ K.bag u) (hw : w ∈ K.bag u)
    (hadj : neighborhoodKernelAdj G L x w) : w = u := by
  have hK := compactKernel_eq_canonical hL K
  subst hK
  by_contra hwu
  simp only [canonicalCompactKernel, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  simp only [canonicalCompactKernel, hu, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx hw
  have hdom_w : KernelDominates G L u w := hw ▸ topDominator_dominates G L w
  have hdom_x : KernelDominates G L u x := by
    intro l hl hlx
    exact hdom_w l hl (hlx.trans (.step hlx.ne_end hadj (.refl hwu)))
  have htop_x_dom_u : KernelDominates G L (topDominator G L x) u :=
    topDominator_dominates_of_dominates hL hdom_x
  have hu_dom_top_x : KernelDominates G L u (topDominator G L x) := by
    have h1 := topDominator_dominates_of_dominates hL htop_x_dom_u
    rwa [hu] at h1
  exact hx (htop_x_dom_u.antisymm hL hu_dom_top_x)

/-- **Lemma `lem:compact-nbr-knl-in-degree`** (`main.tex:845-846`, `938-939`):
every vertex `u` in the compact neighborhood kernel has in-degree at most its in-degree in
the neighborhood kernel `H`. -/
theorem compactKernel_inDegree_le_kernelInDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (K : CompactNeighborhoodKernel G L) (u : V) :
    (K.inNeighbors u).card ≤
      (@Finset.filter V (fun x ↦ neighborhoodKernelAdj G L x u) (Classical.decPred _)
        Finset.univ).card := by
  classical
  have hex : ∀ v ∈ K.inNeighbors u, ∃ x ∈ K.bag v, neighborhoodKernelAdj G L x u := by
    intro v hv
    obtain ⟨hv_rep, hu_rep, hne, x, hx, w, hw, hadj⟩ := K.mem_inNeighbors.mp hv
    have hx_not_u : x ∉ K.bag u :=
      Finset.disjoint_left.mp (K.bag_disjoint v hv_rep u hu_rep hne) hx
    have hwu : w = u := K.entry_eq_rep hL hu_rep hx_not_u hw hadj
    exact ⟨x, hx, hwu ▸ hadj⟩
  let f : V → V := fun v ↦
    if h : v ∈ K.inNeighbors u then Classical.choose (hex v h) else u
  refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
  · have hv' : v ∈ K.inNeighbors u := Finset.mem_coe.mp hv
    simp only [f, hv', ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Classical.choose_spec (hex v hv')).2
  · have hv₁' : v₁ ∈ K.inNeighbors u := Finset.mem_coe.mp hv₁
    have hv₂' : v₂ ∈ K.inNeighbors u := Finset.mem_coe.mp hv₂
    simp only [f, hv₁', hv₂', ↓reduceDIte] at heq
    have hx₁ : Classical.choose (hex v₁ hv₁') ∈ K.bag v₁ := (Classical.choose_spec (hex v₁ hv₁')).1
    have hx₂ : Classical.choose (hex v₂ hv₂') ∈ K.bag v₂ := (Classical.choose_spec (hex v₂ hv₂')).1
    rw [heq] at hx₁
    by_contra hne
    exact Finset.disjoint_left.mp
      (K.bag_disjoint v₁ (K.mem_inNeighbors.mp hv₁').1 v₂ (K.mem_inNeighbors.mp hv₂').1 hne)
      hx₁ hx₂

/-- **Lemma `lem:compact-nbr-knl-in-degree` (degree bound)**:
in-degree in `H_c` is at most `G.degree u`. -/
theorem compactKernel_inDegree_le_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : Finset V} (hL : IsLandmarkSet G L)
    (K : CompactNeighborhoodKernel G L) (u : V) :
    (K.inNeighbors u).card ≤ G.degree u := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  refine (compactKernel_inDegree_le_kernelInDegree hL K u).trans (Finset.card_le_card ?_)
  intro x hx
  rw [Finset.mem_filter] at hx
  exact (SimpleGraph.mem_neighborFinset G u x).mpr (neighborhoodKernelAdj_iff.mp hx.2).1.symm

/-- **Lemma `lem:compact-nbr-knl-in-degree` (maximum-degree bound)**:
in-degree in `H_c` is at most `maxDegree G`. -/
theorem compactKernel_inDegree_le_maxDegree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : Finset V} (hL : IsLandmarkSet G L)
    (K : CompactNeighborhoodKernel G L) (u : V) :
    (K.inNeighbors u).card ≤ maxDegree G :=
  (compactKernel_inDegree_le_degree G hL K u).trans (degree_le_maxDegree G u)

/-- Every in-neighbor `v ∈ K.inNeighbors u` has strictly smaller distance to `L` than `u`. -/
theorem CompactNeighborhoodKernel.inNeighbor_natDist_lt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (K : CompactNeighborhoodKernel G L) {u v : V} (hv : v ∈ K.inNeighbors u) :
    natDistToLandmarks G L v < natDistToLandmarks G L u := by
  obtain ⟨hv_rep, hu_rep, hne, x, hx, w, hw, hadj⟩ := K.mem_inNeighbors.mp hv
  have hx_not_u : x ∉ K.bag u :=
    Finset.disjoint_left.mp (K.bag_disjoint v hv_rep u hu_rep hne) hx
  have hwu : w = u := K.entry_eq_rep hL hu_rep hx_not_u hw hadj
  subst hwu
  have hstep := neighborhoodKernelAdj_natDist hL hadj
  have hle : distToLandmarks G L v ≤ distToLandmarks G L x := K.rep_closest v hv_rep x hx
  rw [← coe_natDistToLandmarks hL v, ← coe_natDistToLandmarks hL x] at hle
  have hle' : natDistToLandmarks G L v ≤ natDistToLandmarks G L x := by exact_mod_cast hle
  omega

/-- Every non-landmark representative `u ∈ K.reps \ L` has an in-neighbor in `H_c`. -/
theorem CompactNeighborhoodKernel.exists_inNeighbor [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (K : CompactNeighborhoodKernel G L) {u : V} (hu : u ∈ K.reps) (hu_notL : u ∉ L) :
    ∃ v ∈ K.inNeighbors u, True := by
  obtain ⟨x, hxu⟩ := exists_neighborhoodKernelAdj_of_notMem hL hu_notL
  obtain ⟨v, hv_rep, hx_bag⟩ := K.bag_cover x
  have hvu : v ≠ u := by
    intro hEq; subst hEq
    have hle := K.rep_closest v hv_rep x hx_bag
    rw [← coe_natDistToLandmarks hL v, ← coe_natDistToLandmarks hL x] at hle
    have hle' : natDistToLandmarks G L v ≤ natDistToLandmarks G L x := by exact_mod_cast hle
    have := neighborhoodKernelAdj_natDist hL hxu
    omega
  exact ⟨v, K.mem_inNeighbors.mpr ⟨hv_rep, hu, hvu, x, hx_bag, u, K.self_mem_bag u hu, hxu⟩,
    trivial⟩

/-- **Compact kernel characterization of valid neighborhood partitionings** (`main.tex:940-941`,
`982-987`): `assign` is a valid neighborhood partitioning iff it maps into `L`, fixes `L`, is
constant on each bag `K.bag u`, and matches an `H_c`-in-neighbor at each `u ∈ K.reps \ L`. -/
theorem isNeighborhoodPartition_iff_compactKernel [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (K : CompactNeighborhoodKernel G L) {assign : V → V} :
    IsNeighborhoodPartition G L assign ↔
      (∀ v, assign v ∈ L) ∧ (∀ u ∈ L, assign u = u) ∧
      (∀ u ∈ K.reps, ∀ w ∈ K.bag u, assign w = assign u) ∧
      (∀ u ∈ K.reps, u ∉ L → ∃ v ∈ K.inNeighbors u, assign v = assign u) := by
  constructor
  · intro hpart
    have hk := (isNeighborhoodPartition_iff_kernelInNeighbor hL).mp hpart
    refine ⟨hk.1, hk.2.1, fun u hu w hw ↦ (K.bag_same_landmark u hu w hw assign hpart).symm,
      fun u hu hu_notL ↦ ?_⟩
    obtain ⟨x, hxu, hx_eq⟩ := hk.2.2 u hu_notL
    obtain ⟨v, hv_rep, hx_bag⟩ := K.bag_cover x
    have hvu : v ≠ u := by
      intro hEq; subst hEq
      have hle := K.rep_closest v hv_rep x hx_bag
      rw [← coe_natDistToLandmarks hL v, ← coe_natDistToLandmarks hL x] at hle
      have hle' : natDistToLandmarks G L v ≤ natDistToLandmarks G L x := by exact_mod_cast hle
      have := neighborhoodKernelAdj_natDist hL hxu
      omega
    refine ⟨v, K.mem_inNeighbors.mpr ⟨hv_rep, hu, hvu, x, hx_bag, u, K.self_mem_bag u hu, hxu⟩, ?_⟩
    exact (K.bag_same_landmark v hv_rep x hx_bag assign hpart).trans hx_eq
  · rintro ⟨hmap, hfix, hconst, hin⟩
    rw [isNeighborhoodPartition_iff_kernelInNeighbor hL]
    refine ⟨hmap, hfix, fun w hw_notL ↦ ?_⟩
    obtain ⟨u, hu_rep, hw_bag⟩ := K.bag_cover w
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨v, hv_in, hv_eq⟩ := hin w hu_rep hw_notL
      obtain ⟨hv_rep, _, hne, x, hx_bag, w', hw'_bag, hxw'⟩ := K.mem_inNeighbors.mp hv_in
      have hx_not_w : x ∉ K.bag w :=
        Finset.disjoint_left.mp (K.bag_disjoint v hv_rep w hu_rep hne) hx_bag
      have hw'_eq : w' = w := K.entry_eq_rep hL hu_rep hx_not_w hw'_bag hxw'
      exact ⟨x, hw'_eq ▸ hxw', (hconst v hv_rep x hx_bag).trans hv_eq⟩
    · obtain ⟨x, hxw⟩ := exists_neighborhoodKernelAdj_of_notMem hL hw_notL
      have hx_bag : x ∈ K.bag u := by
        by_contra hx_not
        exact hwu (K.entry_eq_rep hL hu_rep hx_not hw_bag hxw)
      exact ⟨x, hxw, (hconst u hu_rep x hx_bag).trans (hconst u hu_rep w hw_bag).symm⟩

/-! ### Equidistant Vertices and the `Δ^k` Counting Bound (`main.tex:926-944`) -/

/-- The set of vertices equidistant from at least two distinct landmarks (`main.tex:928`). -/
noncomputable def equidistantVerts [Fintype V] (G : SimpleGraph V) (L : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    2 ≤ (L.filter fun l ↦ G.edist v l = distToLandmarks G L v).card

/-- Membership characterization for `equidistantVerts`. -/
theorem mem_equidistantVerts [Fintype V] {G : SimpleGraph V} {L : Finset V} {v : V}
    [DecidablePred fun l ↦ G.edist v l = distToLandmarks G L v] :
    v ∈ equidistantVerts G L ↔
      2 ≤ (L.filter fun l ↦ G.edist v l = distToLandmarks G L v).card := by
  simp only [equidistantVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  convert Iff.rfl

/-- Every non-landmark representative `u ∈ K.reps \ L` is equidistant from at least two distinct
landmarks (`main.tex:936-937`). -/
theorem CompactNeighborhoodKernel.nonLandmark_reps_subset_equidistant [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (K : CompactNeighborhoodKernel G L) : K.reps \ L ⊆ equidistantVerts G L := by
  classical
  rw [compactKernel_eq_canonical hL K]
  intro u hu
  rw [Finset.mem_sdiff] at hu
  obtain ⟨hu_rep, hu_notL⟩ := hu
  simp only [canonicalCompactKernel, Finset.mem_filter, Finset.mem_univ, true_and] at hu_rep
  obtain ⟨l₁, hl₁, hreach₁⟩ := exists_landmark_kernelReach hL u
  have hl₁_not_dom : ¬ KernelDominates G L l₁ u := by
    intro hdom
    have h1 := topDominator_dominates_of_dominates hL hdom
    rw [hu_rep] at h1
    have hEq := hdom.antisymm hL h1
    exact hu_notL (hEq ▸ hl₁)
  unfold KernelDominates at hl₁_not_dom
  push Not at hl₁_not_dom
  obtain ⟨l₂, hl₂, havoid⟩ := hl₁_not_dom
  have hl_ne : l₁ ≠ l₂ := fun hEq ↦ by
    cases havoid with
    | refl hx => exact hx hEq.symm
    | step hx _ _ => exact hx hEq.symm
  have hmem₁ : l₁ ∈ L.filter fun l ↦ G.edist u l = distToLandmarks G L u :=
    Finset.mem_filter.mpr ⟨hl₁, (kernelReach_iff_edist_eq_distToLandmarks hL hl₁ u).mp hreach₁⟩
  have hmem₂ : l₂ ∈ L.filter fun l ↦ G.edist u l = distToLandmarks G L u :=
    Finset.mem_filter.mpr
      ⟨hl₂, (kernelReach_iff_edist_eq_distToLandmarks hL hl₂ u).mp havoid.to_kernelReach⟩
  simp only [equidistantVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  calc 2 = ({l₁, l₂} : Finset V).card := (Finset.card_pair hl_ne).symm
    _ ≤ (L.filter fun l ↦ G.edist u l = distToLandmarks G L u).card :=
      Finset.card_le_card (Finset.insert_subset hmem₁ (Finset.singleton_subset_iff.mpr hmem₂))

/-- The number of non-landmark representatives `|V_c \ L|` is at most `k = |equidistantVerts G L|`
(`main.tex:937`). -/
theorem CompactNeighborhoodKernel.card_nonLandmark_reps_le_equidistant [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (K : CompactNeighborhoodKernel G L) :
    (K.reps \ L).card ≤ (equidistantVerts G L).card :=
  Finset.card_le_card (K.nonLandmark_reps_subset_equidistant hL)

/-- **Combinatorial core of Theorem `thm:bnp-fpt`** (`main.tex:938-941`):
the total number of valid neighborhood partitionings of `(G, L)` is at most `Δ(G)^k`, where
`Δ(G) = maxDegree G` and `k = (equidistantVerts G L).card`. -/
theorem card_validNeighborhoodPartitions_le_pow [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : Finset V} (hL : IsLandmarkSet G L) :
    Nat.card { assign : V → V // IsNeighborhoodPartition G L assign } ≤
      (maxDegree G) ^ (equidistantVerts G L).card := by
  classical
  rw [Nat.card_eq_fintype_card]
  set K := canonicalCompactKernel G L hL
  set X : Finset V := K.reps \ L
  let chooseParent : { assign : V → V // IsNeighborhoodPartition G L assign } →
      (u : X) → { v : V // v ∈ K.inNeighbors u.1 } := fun a u ↦
    have hu_rep : u.1 ∈ K.reps := (Finset.mem_sdiff.mp u.2).1
    have hu_notL : u.1 ∉ L := (Finset.mem_sdiff.mp u.2).2
    have hex := ((isNeighborhoodPartition_iff_compactKernel hL K).mp a.2).2.2.2 u.1 hu_rep hu_notL
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  have hinj : Function.Injective chooseParent := by
    intro a b hab
    apply Subtype.ext
    funext w
    have hreps : ∀ d : ℕ, ∀ u ∈ K.reps, natDistToLandmarks G L u = d → a.1 u = b.1 u := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro u hu hdu
        by_cases huL : u ∈ L
        · exact (a.2.assign_self huL).trans (b.2.assign_self huL).symm
        · have huX : u ∈ X := Finset.mem_sdiff.mpr ⟨hu, huL⟩
          have hpa := Classical.choose_spec
            (((isNeighborhoodPartition_iff_compactKernel hL K).mp a.2).2.2.2 u hu huL)
          have hpb := Classical.choose_spec
            (((isNeighborhoodPartition_iff_compactKernel hL K).mp b.2).2.2.2 u hu huL)
          have hp_eq : (chooseParent a ⟨u, huX⟩).1 = (chooseParent b ⟨u, huX⟩).1 :=
            congrArg Subtype.val (congrFun hab ⟨u, huX⟩)
          set v := (chooseParent a ⟨u, huX⟩).1
          have hv_in : v ∈ K.inNeighbors u := hpa.1
          have hv_rep : v ∈ K.reps := (K.mem_inNeighbors.mp hv_in).1
          have hlt : natDistToLandmarks G L v < d := hdu ▸ K.inNeighbor_natDist_lt hL hv_in
          have hv_eq : a.1 v = b.1 v := ih _ hlt v hv_rep rfl
          have ha_eq : a.1 v = a.1 u := hpa.2
          have hb_eq : b.1 v = b.1 u := by
            rw [show v = (chooseParent b ⟨u, huX⟩).1 from hp_eq]
            exact hpb.2
          exact ha_eq.symm.trans (hv_eq.trans hb_eq)
    obtain ⟨u, hu_rep, hw_bag⟩ := K.bag_cover w
    have ha_c := ((isNeighborhoodPartition_iff_compactKernel hL K).mp a.2).2.2.1 u hu_rep w hw_bag
    have hb_c := ((isNeighborhoodPartition_iff_compactKernel hL K).mp b.2).2.2.1 u hu_rep w hw_bag
    exact ha_c.trans ((hreps _ u hu_rep rfl).trans hb_c.symm)
  have hcard_le := Fintype.card_le_of_injective chooseParent hinj
  rw [Fintype.card_pi] at hcard_le
  have hprod_le : (∏ u : X, Fintype.card { v : V // v ∈ K.inNeighbors u.1 }) ≤
      (maxDegree G) ^ X.card := by
    calc ∏ u : X, Fintype.card { v : V // v ∈ K.inNeighbors u.1 }
        = ∏ u : X, (K.inNeighbors u.1).card :=
          Finset.prod_congr rfl fun u _ ↦ Fintype.card_coe _
      _ ≤ ∏ _u : X, maxDegree G :=
          Finset.prod_le_prod fun u _ ↦ compactKernel_inDegree_le_maxDegree G hL K u.1
      _ = (maxDegree G) ^ X.card := by simp
  have hpow_le : (maxDegree G) ^ X.card ≤ (maxDegree G) ^ (equidistantVerts G L).card := by
    have hk := K.card_nonLandmark_reps_le_equidistant hL
    by_cases hΔ : maxDegree G = 0
    · by_cases hX : X.card = 0
      · have hE : (equidistantVerts G L).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro v hv
          simp only [equidistantVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hvL : v ∈ L := by
            by_contra hnot
            obtain ⟨x, hxv⟩ := exists_neighborhoodKernelAdj_of_notMem hL hnot
            have hpos : 0 < G.degree v := by
              rw [← G.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr
                ⟨x, (SimpleGraph.mem_neighborFinset G v x).mpr
                  (neighborhoodKernelAdj_iff.mp hxv).1.symm⟩
            have := degree_le_maxDegree G v; omega
          have hsub : (L.filter fun l ↦ G.edist v l = distToLandmarks G L v) ⊆ {v} := by
            intro l hl
            rw [Finset.mem_filter] at hl
            rw [distToLandmarks_eq_zero_iff.mpr hvL, SimpleGraph.edist_eq_zero_iff] at hl
            exact Finset.mem_singleton.mpr hl.2.symm
          have hle1 : (L.filter fun l ↦ G.edist v l = distToLandmarks G L v).card ≤ 1 :=
            (Finset.card_le_card hsub).trans (by simp)
          omega
        rw [hX, hE]
      · rw [hΔ, zero_pow hX]; exact Nat.zero_le _
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hΔ) hk
  exact hcard_le.trans (hprod_le.trans hpow_le)

end CompactKernel

end Papers.arxiv_2112_10973

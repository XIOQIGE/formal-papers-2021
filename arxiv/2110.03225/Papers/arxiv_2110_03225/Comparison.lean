module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinglensana Phanjoubam, Sainkupar Mn
   Mawiong, "On general Sombor index", arXiv:2110.03225, https://arxiv.org/abs/2110.03225, DOI:
   https://doi.org/10.1142/S1793557123500523. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Parametric
public import PaperLib.Combinatorics.TopologicalIndex.Randic
public import Papers.arxiv_2110_03225.Defs

import PaperLib.Combinatorics.TopologicalIndex.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Papers.arxiv_2110_03225.Inequalities

/-!
# General Sombor Index vs. Randić and Sum-Connectivity Indices (`arXiv:2110.03225v1`, §4)

This module formalizes Section 4 of Phanjoubam and Mawiong, *On general Sombor index*
(`arXiv:2110.03225v1`), under standard Lean axioms, establishing sharp comparison bounds between the
general Sombor index $SO_\alpha(G)$ and the general Randić index $R_\alpha(G)$ (Subsection 4.1) and
general sum-connectivity index $\chi_\alpha(G)$ (Subsection 4.2), together with their $\alpha = 1$
specializations to $SO(G)$, $M_2(G)$, and $M_1(G)$, repaired negative-$\alpha$ versions, and
counterexamples showing the necessity of the missing hypotheses in the source text.

## Main declarations

- **Subsection 4.1 (Comparison with $R_\alpha(G)$ and $M_2(G)$)**:
  `Papers.arxiv_2110_03225.theorem4_1_bounds_of_pos`,
  `Papers.arxiv_2110_03225.theorem4_1_left_eq_iff_isRegular`,
  `Papers.arxiv_2110_03225.theorem4_1_right_eq_iff_isRegular`,
  `Papers.arxiv_2110_03225.theorem4_1_bounds_of_neg`,
  `Papers.arxiv_2110_03225.theorem4_1_left_eq_iff_isRegular_of_neg`,
  `Papers.arxiv_2110_03225.theorem4_1_right_eq_iff_isRegular_of_neg`,
  `Papers.arxiv_2110_03225.theorem4_1_counterexample_neg`,
  `Papers.arxiv_2110_03225.corollary4_2_sombor_secondZagreb`,
  `Papers.arxiv_2110_03225.corollary4_2_left_eq_iff_isRegular`,
  `Papers.arxiv_2110_03225.corollary4_2_right_eq_iff_isRegular`.
- **Subsection 4.2 (Comparison with $\chi_\alpha(G)$ and $M_1(G)$)**:
  `Papers.arxiv_2110_03225.theorem4_3_eqn4`,
  `Papers.arxiv_2110_03225.theorem4_3_bounds_of_pos`,
  `Papers.arxiv_2110_03225.theorem4_3_left_eq_iff_isComponentRegular`,
  `Papers.arxiv_2110_03225.theorem4_3_left_eq_iff_isRegular_of_connected`,
  `Papers.arxiv_2110_03225.theorem4_3_repaired_left_of_neg`,
  `Papers.arxiv_2110_03225.theorem4_3_left_eq_iff_isComponentRegular_of_neg`,
  `Papers.arxiv_2110_03225.theorem4_3_counterexample_neg`,
  `Papers.arxiv_2110_03225.theorem4_3_left_eq_counterexample_disconnected`,
  `Papers.arxiv_2110_03225.corollary4_4_sombor_firstZagreb`,
  `Papers.arxiv_2110_03225.corollary4_4_left_eq_iff_isComponentRegular`,
  `Papers.arxiv_2110_03225.corollary4_4_left_eq_iff_isRegular_of_connected`,
  `Papers.arxiv_2110_03225.corollary4_4_left_eq_counterexample_disconnected`.

## Source correspondence

- `main.tex` lines 244–254 (Theorem 4.1): `theorem4_1_bounds_of_pos`,
  `theorem4_1_left_eq_iff_isRegular`, `theorem4_1_right_eq_iff_isRegular`,
  `theorem4_1_bounds_of_neg`, `theorem4_1_left_eq_iff_isRegular_of_neg`,
  `theorem4_1_right_eq_iff_isRegular_of_neg`, `theorem4_1_counterexample_neg`.
- `main.tex` lines 255–257 (Corollary 4.2): `corollary4_2_sombor_secondZagreb`,
  `corollary4_2_left_eq_iff_isRegular`, `corollary4_2_right_eq_iff_isRegular`.
- `main.tex` lines 260–270 (Theorem 4.3 and Equation (4), ``):
  `theorem4_3_eqn4`, `theorem4_3_bounds_of_pos`,
  `theorem4_3_left_eq_iff_isComponentRegular`,
  `theorem4_3_left_eq_iff_isRegular_of_connected`, `theorem4_3_repaired_left_of_neg`,
  `theorem4_3_left_eq_iff_isComponentRegular_of_neg`, `theorem4_3_counterexample_neg`,
  `theorem4_3_left_eq_counterexample_disconnected`.
- `main.tex` lines 271–273 (Corollary 4.4): `corollary4_4_sombor_firstZagreb`,
  `corollary4_4_left_eq_iff_isComponentRegular`,
  `corollary4_4_left_eq_iff_isRegular_of_connected`,
  `corollary4_4_left_eq_counterexample_disconnected`.

## Formalization Notes

1. Theorem 4.1 (`main.tex` line 244) omits `0 < α` and `1 ≤ G.minDegree` (so `δ ≠ 0` and every
   vertex lies on an edge). For `α < 0`, both bounds reverse (`theorem4_1_bounds_of_neg`), and
   the unguarded bounds fail on `pathGraph 3` at `α = -2` (`theorem4_1_counterexample_neg`).
2. Theorem 4.3 (`main.tex` line 260) omits `0 < α`. Equation (4) (``, `main.tex`
   line 264, `theorem4_3_eqn4`) holds for all `α : ℝ` whenever `1 ≤ #G.edgeFinset`, and for
   `α < 0` the lower bound reverses (`theorem4_3_repaired_left_of_neg`) while both unguarded
   bounds fail on `pathGraph 3` at `α = -2` (`theorem4_3_counterexample_neg`). (Note that for
   `α < 0`, the reversed right-hand bound $\sqrt{m \Delta^\alpha \chi_\alpha(G)} \le SO_\alpha(G)$
   does not hold in general, e.g., on $K_{1,8} \sqcup K_9$ at $\alpha = -2$.)
3. The left equality condition in Theorem 4.3 (`main.tex` line 260) and Corollary 4.4 (`main.tex`
   line 272) holds iff `G.IsComponentRegular`, which agrees with `G.IsRegular` on connected
   graphs but holds without global regularity on disconnected component-regular graphs such as
   `K_2 ⊕g K_3` (`theorem4_3_left_eq_counterexample_disconnected`,
   `corollary4_4_left_eq_counterexample_disconnected`).
-/

public section

namespace Papers.arxiv_2110_03225

open SimpleGraph
open scoped Finset

/-! ### 0. Shared Analytic and Graph-Degree Helpers -/

section Helpers

private lemma one_le_degree_of_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

private lemma pos_cast_degree_of_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 0 < (G.degree u : ℝ) :=
  Nat.cast_pos.mpr (one_le_degree_of_adj G h)

private lemma pos_cast_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) : 0 < (G.maxDegree : ℝ) :=
  Nat.cast_pos.mpr (hδ.trans G.minDegree_le_maxDegree)

private lemma isRegular_of_forall_adj_degree_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) (d : ℕ)
    (hd : ∀ u v : V, G.Adj u v → G.degree u = d) : G.IsRegular := by
  refine ⟨d, fun u ↦ ?_⟩
  have hpos : 0 < #(G.neighborFinset u) := by
    rw [G.card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le Nat.zero_lt_one (hδ.trans (G.minDegree_le_degree u))
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact hd u v ((G.mem_neighborFinset u v).mp hv)

private lemma isComponentRegular_iff_isRegular_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.IsComponentRegular ↔ G.IsRegular := by
  refine ⟨fun hcomp ↦ ?_, SimpleGraph.IsRegular.isComponentRegular⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  exact ⟨G.degree v₀, fun u ↦
    (isComponentRegular_iff_reachable_degree_eq G).mp hcomp (hconn.preconnected u v₀)⟩

private lemma edgeDegreeSum_eq_iff_of_cmp {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w₁ w₂ : ℕ → ℕ → ℝ} (hw₁ : ∀ x y, w₁ x y = w₁ y x)
    (hw₂ : ∀ x y, w₂ x y = w₂ y x)
    (hcmp :
      (∀ u v : V, G.Adj u v → w₁ (G.degree u) (G.degree v) ≤ w₂ (G.degree u) (G.degree v)) ∨
      (∀ u v : V, G.Adj u v → w₂ (G.degree u) (G.degree v) ≤ w₁ (G.degree u) (G.degree v))) :
    G.edgeDegreeSum w₁ hw₁ = G.edgeDegreeSum w₂ hw₂ ↔
      ∀ u v : V, G.Adj u v → w₁ (G.degree u) (G.degree v) = w₂ (G.degree u) (G.degree v) := by
  have aux : ∀ {f g : ℕ → ℕ → ℝ} (hf : ∀ x y, f x y = f y x) (hg : ∀ x y, g x y = g y x),
      (∀ u v : V, G.Adj u v → f (G.degree u) (G.degree v) ≤ g (G.degree u) (G.degree v)) →
      (G.edgeDegreeSum f hf = G.edgeDegreeSum g hg ↔
        ∀ u v : V, G.Adj u v → f (G.degree u) (G.degree v) = g (G.degree u) (G.degree v)) := by
    intro f g hf hg hle
    rw [edgeDegreeSum_def, edgeDegreeSum_def, edgeWeightSum_def, edgeWeightSum_def,
      Finset.sum_eq_sum_iff_of_le fun e he ↦ by
        induction e using Sym2.ind with | _ u v => exact hle u v (G.mem_edgeFinset.mp he)]
    exact ⟨fun h u v huv ↦ h s(u, v) (G.mem_edgeFinset.mpr huv), fun h e he ↦ by
      induction e using Sym2.ind with | _ u v => exact h u v (G.mem_edgeFinset.mp he)⟩
  rcases hcmp with hle | hge
  · exact aux hw₁ hw₂ hle
  · rw [eq_comm, aux hw₂ hw₁ hge]
    exact ⟨fun h u v huv ↦ (h u v huv).symm, fun h u v huv ↦ (h u v huv).symm⟩

private lemma rpow_eq_rpow_iff_of_ne_zero {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : r ≠ 0) :
    a ^ r = b ^ r ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h1 : (a ^ r) ^ r⁻¹ = (b ^ r) ^ r⁻¹ := congrArg (· ^ r⁻¹) h
  rwa [← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, mul_inv_cancel₀ hr,
    Real.rpow_one, Real.rpow_one] at h1

private lemma rpow_le_rpow_of_neg {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : r < 0) :
    b ^ r ≤ a ^ r := by
  have h := Real.rpow_le_rpow ha.le hab (neg_pos.mpr hr).le
  rw [show r = -(-r) by ring, Real.rpow_neg (ha.le.trans hab), Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha (-r)) h

private lemma sq_add_sq_rpow_half_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (α : ℝ) :
    (x ^ 2 + y ^ 2) ^ (α / 2) = (x * y) ^ α * (1 / x ^ 2 + 1 / y ^ 2) ^ (α / 2) := by
  have hprod : x ^ 2 + y ^ 2 = (x * y) ^ 2 * (1 / x ^ 2 + 1 / y ^ 2) := by
    have hx0 : x ≠ 0 := hx.ne'; have hy0 : y ≠ 0 := hy.ne'; field_simp; ring
  rw [hprod, Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast (x * y) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat]
  ring_nf

private lemma two_div_sq_rpow_half {c : ℝ} (hc : 0 < c) (α : ℝ) :
    (2 / c ^ 2) ^ (α / 2) = (2 : ℝ) ^ (α / 2) / c ^ α := by
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast c 2,
    ← Real.rpow_mul hc.le, Nat.cast_ofNat]
  ring_nf

private lemma regular_edge_randic_eq {c : ℕ} (hc : 0 < (c : ℝ)) (α : ℝ) :
    ((2 : ℝ) ^ (α / 2) / (c : ℝ) ^ α) * ((c * c : ℕ) : ℝ) ^ α =
      ((c : ℝ) ^ 2 + (c : ℝ) ^ 2) ^ (α / 2) := by
  have hcα : (c : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hc α).ne'
  calc ((2 : ℝ) ^ (α / 2) / (c : ℝ) ^ α) * ((c * c : ℕ) : ℝ) ^ α
      = ((2 : ℝ) ^ (α / 2) / (c : ℝ) ^ α) * ((c : ℝ) ^ (2 : ℕ)) ^ α := by
          simp only [Nat.cast_mul, sq]
    _ = ((2 : ℝ) ^ (α / 2) / (c : ℝ) ^ α) * ((c : ℝ) ^ α * (c : ℝ) ^ α) := by
          rw [← Real.rpow_natCast (c : ℝ) 2, ← Real.rpow_mul hc.le, Nat.cast_ofNat, two_mul,
            Real.rpow_add hc]
    _ = (2 : ℝ) ^ (α / 2) * (c : ℝ) ^ α := by field_simp
    _ = ((c : ℝ) ^ 2 + (c : ℝ) ^ 2) ^ (α / 2) := by
          rw [← two_mul, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (c : ℝ) 2, ← Real.rpow_mul hc.le, Nat.cast_ofNat,
            show (2 : ℝ) * (α / 2) = α by ring]

private lemma inv_sq_add_mono {a₁ b₁ a₂ b₂ : ℝ} (ha : 0 < a₁) (hb : 0 < b₁)
    (ha' : a₁ ≤ a₂) (hb' : b₁ ≤ b₂) :
    1 / a₂ ^ 2 + 1 / b₂ ^ 2 ≤ 1 / a₁ ^ 2 + 1 / b₁ ^ 2 :=
  add_le_add (one_div_le_one_div_of_le (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le ha' 2))
    (one_div_le_one_div_of_le (sq_pos_of_pos hb) (pow_le_pow_left₀ hb.le hb' 2))

private lemma inv_sq_add_eq_two_div_sq_iff {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (hcmp : (x ≤ c ∧ y ≤ c) ∨ (c ≤ x ∧ c ≤ y)) :
    1 / x ^ 2 + 1 / y ^ 2 = 2 / c ^ 2 ↔ x = c ∧ y = c := by
  have h2c : 2 / c ^ 2 = 1 / c ^ 2 + 1 / c ^ 2 := by ring
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; ring⟩
  have hsq : 1 / x ^ 2 = 1 / c ^ 2 ∧ 1 / y ^ 2 = 1 / c ^ 2 := by
    rcases hcmp with ⟨hxc, hyc⟩ | ⟨hcx, hcy⟩
    · have h1 := one_div_le_one_div_of_le (sq_pos_of_pos hx) (pow_le_pow_left₀ hx.le hxc 2)
      have h2 := one_div_le_one_div_of_le (sq_pos_of_pos hy) (pow_le_pow_left₀ hy.le hyc 2)
      exact ⟨by linarith, by linarith⟩
    · have h1 := one_div_le_one_div_of_le (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hcx 2)
      have h2 := one_div_le_one_div_of_le (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hcy 2)
      exact ⟨by linarith, by linarith⟩
  have hxsq : x ^ 2 = c ^ 2 := inv_injective (by simpa only [one_div] using hsq.1)
  have hysq : y ^ 2 = c ^ 2 := inv_injective (by simpa only [one_div] using hsq.2)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma generalSomborIndex_eq_edgeDegreeSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    generalSomborIndex G α =
      G.edgeDegreeSum (fun x y ↦ ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ^ (α / 2))
        (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)]) := by
  rw [generalSomborIndex_def, SimpleGraph.generalSomborIndex_def]

private lemma const_mul_generalRandicIndex_eq_edgeDegreeSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c α : ℝ) :
    c * G.generalRandicIndex α =
      G.edgeDegreeSum (fun x y ↦ c * ((x * y : ℕ) : ℝ) ^ α)
        (fun _ _ ↦ by rw [mul_comm (_ : ℕ)]) := by
  rw [SimpleGraph.generalRandicIndex_def, ← G.edgeDegreeSum_mul_left c]

private lemma generalSumConnectivityIndex_div_eq_edgeDegreeSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.generalSumConnectivityIndex α / (2 : ℝ) ^ (α / 2) =
      G.edgeDegreeSum (fun x y ↦ (((x : ℝ) + (y : ℝ)) ^ 2 / 2) ^ (α / 2))
        (fun _ _ ↦ by rw [add_comm (_ : ℝ)]) := by
  rw [SimpleGraph.generalSumConnectivityIndex_def, div_eq_inv_mul,
    ← G.edgeDegreeSum_mul_left ((2 : ℝ) ^ (α / 2))⁻¹]
  refine G.edgeDegreeSum_congr _ _ fun u v huv ↦ ?_
  have hxy : 0 < (G.degree u : ℝ) + (G.degree v : ℝ) :=
    add_pos (pos_cast_degree_of_adj G huv) (pos_cast_degree_of_adj G huv.symm)
  have h1 : (((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 / 2) ^ (α / 2) =
      ((2 : ℝ) ^ (α / 2))⁻¹ * ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ α := by
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ((G.degree u : ℝ) + (G.degree v : ℝ)) 2,
      ← Real.rpow_mul hxy.le, Nat.cast_ofNat, show (2 : ℝ) * (α / 2) = α by ring,
      div_eq_inv_mul, mul_comm]
  exact h1.symm

private lemma pathGraph_three_degree (i : Fin 3) :
    (pathGraph 3).degree i = if i = 1 then 2 else 1 := by
  fin_cases i
  · simpa using degree_pathGraph_zero (l := 3) (by decide)
  · simpa using degree_pathGraph_of_interior (l := 3) (i := ⟨1, by decide⟩) (by decide) (by decide)
  · simpa using degree_pathGraph_last (l := 3) (by decide)

private lemma pathGraph_three_minDegree : (pathGraph 3).minDegree = 1 :=
  le_antisymm
    ((pathGraph 3).minDegree_le_degree 0 |>.trans_eq (by simp [pathGraph_three_degree]))
    (le_minDegree_of_forall_le_degree _ _ fun i ↦ by
      rw [pathGraph_three_degree]; split_ifs <;> decide)

private lemma pathGraph_three_maxDegree : (pathGraph 3).maxDegree = 2 :=
  le_antisymm
    (maxDegree_le_of_forall_degree_le _ _ fun i ↦ by
      rw [pathGraph_three_degree]; split_ifs <;> decide)
    ((by simp [pathGraph_three_degree] : 2 = (pathGraph 3).degree 1) ▸
      (pathGraph 3).degree_le_maxDegree 1)

private lemma pathGraph_three_not_isRegular : ¬ (pathGraph 3).IsRegular := by
  rw [isRegular_iff_minDegree_eq_maxDegree, pathGraph_three_minDegree, pathGraph_three_maxDegree]
  decide

private lemma pathGraph_three_card_edgeFinset : #(pathGraph 3).edgeFinset = 2 := by
  have h := edgeDegreeSum_pathGraph_of_three_le (l := 3) (by decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  rw [edgeDegreeSum_const, mul_one] at h
  exact_mod_cast (by norm_num at h; exact h : (#(pathGraph 3).edgeFinset : ℝ) = (2 : ℕ))

private lemma sum_deg_inl {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel (G ⊕g H).Adj] (u : V) :
    (G ⊕g H).degree (.inl u) = G.degree u := by
  have hnb : (G ⊕g H).neighborFinset (.inl u) = (G.neighborFinset u).disjSum ∅ := by
    ext (v | w) <;> simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, Finset.card_empty, add_zero,
    card_neighborFinset_eq_degree]

private lemma sum_deg_inr {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (w : W) :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  have hnb : (G ⊕g H).neighborFinset (.inr w) = (∅ : Finset V).disjSum (H.neighborFinset w) := by
    ext (v | w') <;> simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, Finset.card_empty, zero_add,
    card_neighborFinset_eq_degree]

private lemma one_le_minDegree_top_fin_two_sum_top_fin_three :
    1 ≤ ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).minDegree := by
  refine le_minDegree_of_forall_le_degree _ _ fun x ↦ ?_
  cases x with
  | inl u => rw [sum_deg_inl, complete_graph_degree]; simp
  | inr v => rw [sum_deg_inr, complete_graph_degree]; simp

end Helpers

/-! ### 1. General Sombor Index and General Randić Index -/

section RandicComparison

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma edge_randic_lower_of_rpow {c : ℕ} (hc : 0 < (c : ℝ)) (α : ℝ)
    {u v : V} (huv : G.Adj u v)
    (hle : (2 / (c : ℝ) ^ 2) ^ (α / 2) ≤
      (1 / (G.degree u : ℝ) ^ 2 + 1 / (G.degree v : ℝ) ^ 2) ^ (α / 2)) :
    (2 ^ (α / 2) / (c : ℝ) ^ α) * ((G.degree u * G.degree v : ℕ) : ℝ) ^ α ≤
      ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2) := by
  have hdu := pos_cast_degree_of_adj G huv
  have hdv := pos_cast_degree_of_adj G huv.symm
  rw [sq_add_sq_rpow_half_eq hdu hdv α, Nat.cast_mul, mul_comm (_ / _),
    ← two_div_sq_rpow_half hc α]
  exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (mul_pos hdu hdv).le α)

private lemma edge_randic_upper_of_rpow {c : ℕ} (hc : 0 < (c : ℝ)) (α : ℝ)
    {u v : V} (huv : G.Adj u v)
    (hle : (1 / (G.degree u : ℝ) ^ 2 + 1 / (G.degree v : ℝ) ^ 2) ^ (α / 2) ≤
      (2 / (c : ℝ) ^ 2) ^ (α / 2)) :
    ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2) ≤
      (2 ^ (α / 2) / (c : ℝ) ^ α) * ((G.degree u * G.degree v : ℕ) : ℝ) ^ α := by
  have hdu := pos_cast_degree_of_adj G huv
  have hdv := pos_cast_degree_of_adj G huv.symm
  rw [sq_add_sq_rpow_half_eq hdu hdv α, Nat.cast_mul, mul_comm (_ / _),
    ← two_div_sq_rpow_half hc α]
  exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (mul_pos hdu hdv).le α)

private lemma edge_randic_max_lower_pos (hδ : 1 ≤ G.minDegree) {α : ℝ}
    (hα : 0 < α) {u v : V} (huv : G.Adj u v) :
    (2 ^ (α / 2) / (G.maxDegree : ℝ) ^ α) * ((G.degree u * G.degree v : ℕ) : ℝ) ^ α ≤
      ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2) := by
  refine edge_randic_lower_of_rpow G (pos_cast_maxDegree G hδ) α huv ?_
  rw [show (2 : ℝ) / (G.maxDegree : ℝ) ^ 2 =
    1 / (G.maxDegree : ℝ) ^ 2 + 1 / (G.maxDegree : ℝ) ^ 2 by ring]
  exact Real.rpow_le_rpow (by positivity)
    (inv_sq_add_mono (pos_cast_degree_of_adj G huv) (pos_cast_degree_of_adj G huv.symm)
      (Nat.cast_le.mpr (G.degree_le_maxDegree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree v)))
    (by linarith)

private lemma edge_randic_min_upper_pos (hδ : 1 ≤ G.minDegree) {α : ℝ} (hα : 0 < α)
    {u v : V} (huv : G.Adj u v) :
    ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2) ≤
      (2 ^ (α / 2) / (G.minDegree : ℝ) ^ α) * ((G.degree u * G.degree v : ℕ) : ℝ) ^ α := by
  have hδpos : 0 < (G.minDegree : ℝ) := Nat.cast_pos.mpr hδ
  refine edge_randic_upper_of_rpow G hδpos α huv ?_
  rw [show (2 : ℝ) / (G.minDegree : ℝ) ^ 2 =
    1 / (G.minDegree : ℝ) ^ 2 + 1 / (G.minDegree : ℝ) ^ 2 by ring]
  exact Real.rpow_le_rpow (by positivity)
    (inv_sq_add_mono hδpos hδpos (Nat.cast_le.mpr (G.minDegree_le_degree u))
      (Nat.cast_le.mpr (G.minDegree_le_degree v))) (by linarith)

private lemma edge_randic_min_lower_neg (hδ : 1 ≤ G.minDegree) {α : ℝ} (hα : α < 0)
    {u v : V} (huv : G.Adj u v) :
    (2 ^ (α / 2) / (G.minDegree : ℝ) ^ α) * ((G.degree u * G.degree v : ℕ) : ℝ) ^ α ≤
      ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2) := by
  have hδpos : 0 < (G.minDegree : ℝ) := Nat.cast_pos.mpr hδ
  have hdu := pos_cast_degree_of_adj G huv
  have hdv := pos_cast_degree_of_adj G huv.symm
  refine edge_randic_lower_of_rpow G hδpos α huv ?_
  rw [show (2 : ℝ) / (G.minDegree : ℝ) ^ 2 =
    1 / (G.minDegree : ℝ) ^ 2 + 1 / (G.minDegree : ℝ) ^ 2 by ring]
  exact rpow_le_rpow_of_neg (by positivity)
    (inv_sq_add_mono hδpos hδpos (Nat.cast_le.mpr (G.minDegree_le_degree u))
      (Nat.cast_le.mpr (G.minDegree_le_degree v))) (by linarith)

private lemma edge_randic_max_upper_neg (hδ : 1 ≤ G.minDegree) {α : ℝ}
    (hα : α < 0) {u v : V} (huv : G.Adj u v) :
    ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2) ≤
      (2 ^ (α / 2) / (G.maxDegree : ℝ) ^ α) * ((G.degree u * G.degree v : ℕ) : ℝ) ^ α := by
  have hΔ := pos_cast_maxDegree G hδ
  have hdu := pos_cast_degree_of_adj G huv
  have hdv := pos_cast_degree_of_adj G huv.symm
  refine edge_randic_upper_of_rpow G hΔ α huv ?_
  rw [show (2 : ℝ) / (G.maxDegree : ℝ) ^ 2 =
    1 / (G.maxDegree : ℝ) ^ 2 + 1 / (G.maxDegree : ℝ) ^ 2 by ring]
  exact rpow_le_rpow_of_neg (by positivity)
    (inv_sq_add_mono hdu hdv
      (Nat.cast_le.mpr (G.degree_le_maxDegree u)) (Nat.cast_le.mpr (G.degree_le_maxDegree v)))
    (by linarith)

private lemma randic_const_eq_iff_isRegular (hδ : 1 ≤ G.minDegree) (c : ℕ)
    (hc : 0 < (c : ℝ)) (hbound : (∀ u : V, G.degree u ≤ c) ∨ (∀ u : V, c ≤ G.degree u))
    (hregc : G.IsRegular → ∀ u : V, G.degree u = c) {α : ℝ} (hα : α ≠ 0)
    (hcmp :
      (∀ u v : V, G.Adj u v →
        (2 ^ (α / 2) / (c : ℝ) ^ α) * ((G.degree u * G.degree v : ℕ) : ℝ) ^ α ≤
          ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2)) ∨
      (∀ u v : V, G.Adj u v →
        ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2) ≤
          (2 ^ (α / 2) / (c : ℝ) ^ α) * ((G.degree u * G.degree v : ℕ) : ℝ) ^ α)) :
    (2 ^ (α / 2) / (c : ℝ) ^ α) * G.generalRandicIndex α = generalSomborIndex G α ↔
      G.IsRegular := by
  rw [const_mul_generalRandicIndex_eq_edgeDegreeSum, generalSomborIndex_eq_edgeDegreeSum,
    edgeDegreeSum_eq_iff_of_cmp G _ _ hcmp]
  refine ⟨fun h ↦ isRegular_of_forall_adj_degree_eq G hδ c fun u v huv ↦ ?_, ?_⟩
  · have hdu := pos_cast_degree_of_adj G huv
    have hdv := pos_cast_degree_of_adj G huv.symm
    have heq := h u v huv
    rw [sq_add_sq_rpow_half_eq hdu hdv α, Nat.cast_mul, mul_comm (_ / _),
      ← two_div_sq_rpow_half hc α] at heq
    have hrpow := mul_left_cancel₀ (Real.rpow_pos_of_pos (mul_pos hdu hdv) α).ne' heq
    have h2c : (0 : ℝ) < 2 / (c : ℝ) ^ 2 := by positivity
    have hinv : (0 : ℝ) < 1 / (G.degree u : ℝ) ^ 2 + 1 / (G.degree v : ℝ) ^ 2 := by positivity
    rw [rpow_eq_rpow_iff_of_ne_zero h2c hinv (div_ne_zero hα two_ne_zero), eq_comm] at hrpow
    have hdeg_cmp : ((G.degree u : ℝ) ≤ c ∧ (G.degree v : ℝ) ≤ c) ∨
        ((c : ℝ) ≤ G.degree u ∧ (c : ℝ) ≤ G.degree v) := hbound.elim
      (fun hb ↦ Or.inl ⟨Nat.cast_le.mpr (hb u), Nat.cast_le.mpr (hb v)⟩)
      (fun hb ↦ Or.inr ⟨Nat.cast_le.mpr (hb u), Nat.cast_le.mpr (hb v)⟩)
    rw [inv_sq_add_eq_two_div_sq_iff hdu hdv hc hdeg_cmp] at hrpow
    exact Nat.cast_injective hrpow.1
  · intro hreg u v _
    rw [hregc hreg u, hregc hreg v]
    exact regular_edge_randic_eq hc α

/-- Lower and upper bounds comparing the general Sombor index $SO_\alpha(G)$ and the general
Randić index $R_\alpha(G)$ for $\alpha > 0$ on a finite simple graph without isolated vertices
($1 \le \delta(G)$):
$$\frac{2^{\alpha / 2}}{\Delta(G)^\alpha} R_\alpha(G) \le SO_\alpha(G)
  \le \frac{2^{\alpha / 2}}{\delta(G)^\alpha} R_\alpha(G).$$ -/
theorem theorem4_1_bounds_of_pos (hδ : 1 ≤ G.minDegree) {α : ℝ} (hα : 0 < α) :
    (2 ^ (α / 2) / (G.maxDegree : ℝ) ^ α) * G.generalRandicIndex α ≤ generalSomborIndex G α ∧
      generalSomborIndex G α ≤ (2 ^ (α / 2) / (G.minDegree : ℝ) ^ α) * G.generalRandicIndex α := by
  rw [const_mul_generalRandicIndex_eq_edgeDegreeSum, const_mul_generalRandicIndex_eq_edgeDegreeSum,
    generalSomborIndex_eq_edgeDegreeSum]
  exact ⟨G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ huv ↦ edge_randic_max_lower_pos G hδ hα huv,
    G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ huv ↦ edge_randic_min_upper_pos G hδ hα huv⟩

/-- Left equality in the $SO_\alpha(G)$–$R_\alpha(G)$ comparison for $\alpha > 0$ holds if and
only if `G` is regular (assuming `1 ≤ G.minDegree`). -/
theorem theorem4_1_left_eq_iff_isRegular (hδ : 1 ≤ G.minDegree) {α : ℝ} (hα : 0 < α) :
    (2 ^ (α / 2) / (G.maxDegree : ℝ) ^ α) * G.generalRandicIndex α = generalSomborIndex G α ↔
      G.IsRegular :=
  randic_const_eq_iff_isRegular G hδ G.maxDegree (pos_cast_maxDegree G hδ)
    (Or.inl G.degree_le_maxDegree) (fun hreg u ↦ by
      rw [hreg.isRegularOfDegree_minDegree u, (isRegular_iff_minDegree_eq_maxDegree G).mp hreg])
    hα.ne' (Or.inl fun _ _ huv ↦ edge_randic_max_lower_pos G hδ hα huv)

/-- Right equality in the $SO_\alpha(G)$–$R_\alpha(G)$ comparison for $\alpha > 0$ holds if and
only if `G` is regular (assuming `1 ≤ G.minDegree`). -/
theorem theorem4_1_right_eq_iff_isRegular (hδ : 1 ≤ G.minDegree) {α : ℝ} (hα : 0 < α) :
    generalSomborIndex G α = (2 ^ (α / 2) / (G.minDegree : ℝ) ^ α) * G.generalRandicIndex α ↔
      G.IsRegular := by
  rw [eq_comm]
  exact randic_const_eq_iff_isRegular G hδ G.minDegree (Nat.cast_pos.mpr hδ)
    (Or.inr G.minDegree_le_degree) (fun hreg ↦ hreg.isRegularOfDegree_minDegree)
    hα.ne' (Or.inr fun _ _ huv ↦ edge_randic_min_upper_pos G hδ hα huv)

/-- Sharp repair of the $SO_\alpha(G)$–$R_\alpha(G)$ comparison for negative exponents
$\alpha < 0$ (assuming `1 ≤ G.minDegree`), where both bounds reverse:
$$\frac{2^{\alpha / 2}}{\delta(G)^\alpha} R_\alpha(G) \le SO_\alpha(G)
  \le \frac{2^{\alpha / 2}}{\Delta(G)^\alpha} R_\alpha(G).$$ -/
theorem theorem4_1_bounds_of_neg (hδ : 1 ≤ G.minDegree) {α : ℝ} (hα : α < 0) :
    (2 ^ (α / 2) / (G.minDegree : ℝ) ^ α) * G.generalRandicIndex α ≤ generalSomborIndex G α ∧
      generalSomborIndex G α ≤ (2 ^ (α / 2) / (G.maxDegree : ℝ) ^ α) * G.generalRandicIndex α := by
  rw [const_mul_generalRandicIndex_eq_edgeDegreeSum, const_mul_generalRandicIndex_eq_edgeDegreeSum,
    generalSomborIndex_eq_edgeDegreeSum]
  exact ⟨G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ huv ↦ edge_randic_min_lower_neg G hδ hα huv,
    G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ huv ↦ edge_randic_max_upper_neg G hδ hα huv⟩

/-- Left equality in the reversed $SO_\alpha(G)$–$R_\alpha(G)$ comparison for $\alpha < 0$ holds
if and only if `G` is regular (assuming `1 ≤ G.minDegree`). -/
theorem theorem4_1_left_eq_iff_isRegular_of_neg (hδ : 1 ≤ G.minDegree) {α : ℝ} (hα : α < 0) :
    (2 ^ (α / 2) / (G.minDegree : ℝ) ^ α) * G.generalRandicIndex α = generalSomborIndex G α ↔
      G.IsRegular :=
  randic_const_eq_iff_isRegular G hδ G.minDegree (Nat.cast_pos.mpr hδ)
    (Or.inr G.minDegree_le_degree) (fun hreg ↦ hreg.isRegularOfDegree_minDegree)
    hα.ne (Or.inl fun _ _ huv ↦ edge_randic_min_lower_neg G hδ hα huv)

/-- Right equality in the reversed $SO_\alpha(G)$–$R_\alpha(G)$ comparison for $\alpha < 0$ holds
if and only if `G` is regular (assuming `1 ≤ G.minDegree`). -/
theorem theorem4_1_right_eq_iff_isRegular_of_neg (hδ : 1 ≤ G.minDegree) {α : ℝ} (hα : α < 0) :
    generalSomborIndex G α = (2 ^ (α / 2) / (G.maxDegree : ℝ) ^ α) * G.generalRandicIndex α ↔
      G.IsRegular := by
  rw [eq_comm]
  exact randic_const_eq_iff_isRegular G hδ G.maxDegree (pos_cast_maxDegree G hδ)
    (Or.inl G.degree_le_maxDegree) (fun hreg u ↦ by
      rw [hreg.isRegularOfDegree_minDegree u, (isRegular_iff_minDegree_eq_maxDegree G).mp hreg])
    hα.ne (Or.inr fun _ _ huv ↦ edge_randic_max_upper_neg G hδ hα huv)

/-- Counterexample showing that the unguarded $SO_\alpha(G)$–$R_\alpha(G)$ bounds fail for
negative exponents: on `pathGraph 3` (connected, `1 ≤ minDegree`, non-regular) at $\alpha = -2$,
$SO_{-2}(P_3) = 2 / 5$ strictly violates both the upper bound $1 / 4$ and the lower bound $1$. -/
theorem theorem4_1_counterexample_neg :
    (pathGraph 3).Connected ∧ 1 ≤ (pathGraph 3).minDegree ∧ ¬ (pathGraph 3).IsRegular ∧
      generalSomborIndex (pathGraph 3) (-2) <
        (2 ^ ((-2 : ℝ) / 2) / ((pathGraph 3).maxDegree : ℝ) ^ (-2 : ℝ)) *
          (pathGraph 3).generalRandicIndex (-2) ∧
      (2 ^ ((-2 : ℝ) / 2) / ((pathGraph 3).minDegree : ℝ) ^ (-2 : ℝ)) *
          (pathGraph 3).generalRandicIndex (-2) <
        generalSomborIndex (pathGraph 3) (-2) := by
  have hso : generalSomborIndex (pathGraph 3) (-2) = 2 / 5 := by
    rw [generalSomborIndex_eq_edgeDegreeSum, edgeDegreeSum_pathGraph_of_three_le (by decide)]
    norm_num [Real.rpow_neg]
  have hran : (pathGraph 3).generalRandicIndex (-2) = 1 / 2 := by
    rw [SimpleGraph.generalRandicIndex_def, edgeDegreeSum_pathGraph_of_three_le (by decide)]
    norm_num [Real.rpow_neg]
  refine ⟨SimpleGraph.connected_pathGraph.mpr (by decide), by rw [pathGraph_three_minDegree],
    pathGraph_three_not_isRegular, ?_, ?_⟩
  · rw [hso, pathGraph_three_maxDegree, hran]; norm_num [Real.rpow_neg]
  · rw [hso, pathGraph_three_minDegree, hran]; norm_num [Real.rpow_neg]

/-- Specialization at $\alpha = 1$ comparing the Sombor index $SO(G)$ and the second Zagreb index
$M_2(G)$ on a finite simple graph without isolated vertices ($1 \le \delta(G)$):
$$\frac{\sqrt{2}}{\Delta(G)} M_2(G) \le SO(G) \le \frac{\sqrt{2}}{\delta(G)} M_2(G).$$ -/
theorem corollary4_2_sombor_secondZagreb (hδ : 1 ≤ G.minDegree) :
    Real.sqrt 2 / (G.maxDegree : ℝ) * G.secondZagrebIndex ≤ G.somborIndex ∧
      G.somborIndex ≤ Real.sqrt 2 / (G.minDegree : ℝ) * G.secondZagrebIndex := by
  have h := theorem4_1_bounds_of_pos G hδ (α := 1) zero_lt_one
  simpa [Real.sqrt_eq_rpow, SimpleGraph.generalRandicIndex_one, generalSomborIndex_one] using h

/-- Left equality in the $SO(G)$–$M_2(G)$ comparison holds if and only if `G` is regular
(assuming `1 ≤ G.minDegree`). -/
theorem corollary4_2_left_eq_iff_isRegular (hδ : 1 ≤ G.minDegree) :
    Real.sqrt 2 / (G.maxDegree : ℝ) * G.secondZagrebIndex = G.somborIndex ↔ G.IsRegular := by
  have h := theorem4_1_left_eq_iff_isRegular G hδ (α := 1) zero_lt_one
  simpa [Real.sqrt_eq_rpow, SimpleGraph.generalRandicIndex_one, generalSomborIndex_one] using h

/-- Right equality in the $SO(G)$–$M_2(G)$ comparison holds if and only if `G` is regular
(assuming `1 ≤ G.minDegree`). -/
theorem corollary4_2_right_eq_iff_isRegular (hδ : 1 ≤ G.minDegree) :
    G.somborIndex = Real.sqrt 2 / (G.minDegree : ℝ) * G.secondZagrebIndex ↔ G.IsRegular := by
  have h := theorem4_1_right_eq_iff_isRegular G hδ (α := 1) zero_lt_one
  simpa [Real.sqrt_eq_rpow, SimpleGraph.generalRandicIndex_one, generalSomborIndex_one] using h

end RandicComparison

/-! ### 2. General Sombor Index and General Sum-Connectivity Index -/

section SumConnectivityComparison

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma edge_sumConn_lower_of_pos {α : ℝ} (hα : 0 < α) {u v : V} (huv : G.Adj u v) :
    (((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 / 2) ^ (α / 2) ≤
      ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2) := by
  have hdu := pos_cast_degree_of_adj G huv
  have hdv := pos_cast_degree_of_adj G huv.symm
  have hsq : ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 / 2 ≤
      (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((G.degree u : ℝ) - G.degree v)]
  exact Real.rpow_le_rpow (by positivity) hsq (by linarith)

private lemma edge_sumConn_upper_of_neg {α : ℝ} (hα : α < 0) {u v : V} (huv : G.Adj u v) :
    ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2) ≤
      (((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 / 2) ^ (α / 2) := by
  have hdu := pos_cast_degree_of_adj G huv
  have hdv := pos_cast_degree_of_adj G huv.symm
  have hsq : ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 / 2 ≤
      (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((G.degree u : ℝ) - G.degree v)]
  exact rpow_le_rpow_of_neg (by positivity) hsq (by linarith)

private lemma sumConn_eq_iff_isComponentRegular_of_edge_cmp {α : ℝ} (hα : α ≠ 0)
    (hcmp :
      (∀ u v : V, G.Adj u v →
        (((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 / 2) ^ (α / 2) ≤
          ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2)) ∨
      (∀ u v : V, G.Adj u v →
        ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2) ≤
          (((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 / 2) ^ (α / 2))) :
    G.generalSumConnectivityIndex α / (2 : ℝ) ^ (α / 2) = generalSomborIndex G α ↔
      G.IsComponentRegular := by
  rw [generalSumConnectivityIndex_div_eq_edgeDegreeSum, generalSomborIndex_eq_edgeDegreeSum,
    edgeDegreeSum_eq_iff_of_cmp G _ _ hcmp, isComponentRegular_iff_adj_degree_eq]
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ by rw [h huv]; congr 1; ring⟩
  have hdu := pos_cast_degree_of_adj G huv
  have hdv := pos_cast_degree_of_adj G huv.symm
  have h1 : (0 : ℝ) < ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ 2 / 2 := by positivity
  have h2 : (0 : ℝ) < (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 := by positivity
  have heq := (rpow_eq_rpow_iff_of_ne_zero h1 h2 (div_ne_zero hα two_ne_zero)).mp (h u v huv)
  have hsq : ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 = 0 := by linarith
  exact Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Equation (4) (``, `main.tex` line 264): for any finite simple graph `G` with at
least one edge (`1 ≤ #G.edgeFinset`) and any `α : ℝ`, Radon's inequality (`p = 1`) gives
$$\frac{SO_\alpha(G)^2}{\chi_\alpha(G)} \le
  \sum_{uv \in E(G)} \left(\frac{d_G(u)^2 + d_G(v)^2}{d_G(u) + d_G(v)}\right)^\alpha.$$ -/
theorem theorem4_3_eqn4 (hm : 1 ≤ #G.edgeFinset) (α : ℝ) :
    generalSomborIndex G α ^ 2 / G.generalSumConnectivityIndex α ≤
      G.edgeDegreeSum (fun x y ↦ (((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / ((x : ℝ) + (y : ℝ))) ^ α)
        (fun x y ↦ by rw [add_comm ((x : ℝ) ^ 2), add_comm (x : ℝ)]) := by
  have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp hm
  let a : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ (α / 2),
      fun _ _ ↦ by dsimp only; rw [add_comm]⟩
  let b : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ α,
      fun _ _ ↦ by dsimp only; rw [add_comm]⟩
  have ha : ∀ e ∈ G.edgeFinset, 0 < a e := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
      have hdu := pos_cast_degree_of_adj G (G.mem_edgeFinset.mp he)
      have hdv := pos_cast_degree_of_adj G (G.mem_edgeFinset.mp he).symm
      exact Real.rpow_pos_of_pos (by positivity) (α / 2)
  have hb : ∀ e ∈ G.edgeFinset, 0 < b e := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
      have hdu := pos_cast_degree_of_adj G (G.mem_edgeFinset.mp he)
      have hdv := pos_cast_degree_of_adj G (G.mem_edgeFinset.mp he).symm
      exact Real.rpow_pos_of_pos (by positivity) α
  have hradon := radon_ineq_finset hne ha hb one_pos
  have hsuma : ∑ e ∈ G.edgeFinset, a e = generalSomborIndex G α :=
    (generalSomborIndex_eq_sum_edgeFinset G α).symm
  have hsumb : ∑ e ∈ G.edgeFinset, b e = G.generalSumConnectivityIndex α := by
    rw [SimpleGraph.generalSumConnectivityIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  have hrhs : ∑ e ∈ G.edgeFinset, a e ^ ((1 : ℝ) + 1) / b e ^ (1 : ℝ) =
      G.edgeDegreeSum (fun x y ↦ (((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / ((x : ℝ) + (y : ℝ))) ^ α)
        (fun x y ↦ by rw [add_comm ((x : ℝ) ^ 2), add_comm (x : ℝ)]) := by
    rw [edgeDegreeSum_def, edgeWeightSum_def]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      have huv := G.mem_edgeFinset.mp he
      have hdu := pos_cast_degree_of_adj G huv
      have hdv := pos_cast_degree_of_adj G huv.symm
      have ha_sq : a s(u, v) ^ ((1 : ℝ) + 1) =
          ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2) ^ α := by
        dsimp only [a, Sym2.lift_mk]
        rw [← Real.rpow_mul (by positivity), show (α / 2) * ((1 : ℝ) + 1) = α by ring]
      have hb_one : b s(u, v) ^ (1 : ℝ) = ((G.degree u : ℝ) + (G.degree v : ℝ)) ^ α := by
        dsimp only [b, Sym2.lift_mk]; exact Real.rpow_one _
      rw [ha_sq, hb_one, ← Real.div_rpow (by positivity) (by positivity)]
      rfl
  rw [hsuma, hsumb, hrhs, Real.rpow_one, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num,
    Real.rpow_natCast] at hradon
  exact hradon

/-- Comparison bounds between the general Sombor index $SO_\alpha(G)$ and the general
sum-connectivity index $\chi_\alpha(G)$ for $\alpha > 0$:
$$\frac{\chi_\alpha(G)}{2^{\alpha / 2}} \le SO_\alpha(G)
  \le \sqrt{|E(G)| \cdot \Delta(G)^\alpha \cdot \chi_\alpha(G)}.$$ -/
theorem theorem4_3_bounds_of_pos {α : ℝ} (hα : 0 < α) :
    G.generalSumConnectivityIndex α / (2 : ℝ) ^ (α / 2) ≤ generalSomborIndex G α ∧
      generalSomborIndex G α ≤
        Real.sqrt ((#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ α *
          G.generalSumConnectivityIndex α) := by
  constructor
  · rw [generalSumConnectivityIndex_div_eq_edgeDegreeSum, generalSomborIndex_eq_edgeDegreeSum]
    exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ huv ↦ edge_sumConn_lower_of_pos G hα huv
  · rcases G.edgeFinset.eq_empty_or_nonempty with hem | hne
    · rw [generalSomborIndex_eq_sum_edgeFinset, hem, Finset.sum_empty, Finset.card_empty,
        Nat.cast_zero, zero_mul, zero_mul, Real.sqrt_zero]
    · have hsum_le :
          G.edgeDegreeSum (fun x y ↦ (((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / ((x : ℝ) + (y : ℝ))) ^ α)
            (fun x y ↦ by rw [add_comm ((x : ℝ) ^ 2), add_comm (x : ℝ)]) ≤
            (#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) ^ α := by
        rw [← G.edgeDegreeSum_const ((G.maxDegree : ℝ) ^ α)]
        refine G.edgeDegreeSum_le_edgeDegreeSum _ _ fun u v huv ↦ ?_
        have hdu := pos_cast_degree_of_adj G huv
        have hdv := pos_cast_degree_of_adj G huv.symm
        have hle_u : (G.degree u : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree u)
        have hle_v : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
        refine Real.rpow_le_rpow (by positivity) ?_ hα.le
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hle := (theorem4_3_eqn4 G hne.card_pos α).trans hsum_le
      exact Real.le_sqrt_of_sq_le
        ((div_le_iff₀ (G.generalSumConnectivityIndex_pos hne α)).mp hle)

/-- Exact characterization of left equality in the $SO_\alpha(G)$–$\chi_\alpha(G)$ comparison for
$\alpha > 0$: equality holds if and only if `G` is component-regular (`G.IsComponentRegular`). -/
theorem theorem4_3_left_eq_iff_isComponentRegular {α : ℝ} (hα : 0 < α) :
    G.generalSumConnectivityIndex α / (2 : ℝ) ^ (α / 2) = generalSomborIndex G α ↔
      G.IsComponentRegular :=
  sumConn_eq_iff_isComponentRegular_of_edge_cmp G hα.ne'
    (Or.inl fun _ _ huv ↦ edge_sumConn_lower_of_pos G hα huv)

/-- On any connected finite simple graph, left equality in the $SO_\alpha(G)$–$\chi_\alpha(G)$
comparison for $\alpha > 0$ holds if and only if `G` is regular. -/
theorem theorem4_3_left_eq_iff_isRegular_of_connected (hconn : G.Connected) {α : ℝ} (hα : 0 < α) :
    G.generalSumConnectivityIndex α / (2 : ℝ) ^ (α / 2) = generalSomborIndex G α ↔
      G.IsRegular :=
  (theorem4_3_left_eq_iff_isComponentRegular G hα).trans
    (isComponentRegular_iff_isRegular_of_connected hconn)

/-- Repaired lower-bound direction of the $SO_\alpha(G)$–$\chi_\alpha(G)$ comparison for
$\alpha < 0$, where the inequality reverses:
$$SO_\alpha(G) \le \frac{\chi_\alpha(G)}{2^{\alpha / 2}}.$$ -/
theorem theorem4_3_repaired_left_of_neg {α : ℝ} (hα : α < 0) :
    generalSomborIndex G α ≤ G.generalSumConnectivityIndex α / (2 : ℝ) ^ (α / 2) := by
  rw [generalSomborIndex_eq_edgeDegreeSum, generalSumConnectivityIndex_div_eq_edgeDegreeSum]
  exact G.edgeDegreeSum_le_edgeDegreeSum _ _ fun _ _ huv ↦ edge_sumConn_upper_of_neg G hα huv

/-- Exact characterization of equality in the reversed $SO_\alpha(G)$–$\chi_\alpha(G)$ bound for
$\alpha < 0$: equality holds if and only if `G` is component-regular. -/
theorem theorem4_3_left_eq_iff_isComponentRegular_of_neg {α : ℝ} (hα : α < 0) :
    generalSomborIndex G α = G.generalSumConnectivityIndex α / (2 : ℝ) ^ (α / 2) ↔
      G.IsComponentRegular := by
  rw [eq_comm]
  exact sumConn_eq_iff_isComponentRegular_of_edge_cmp G hα.ne
    (Or.inr fun _ _ huv ↦ edge_sumConn_upper_of_neg G hα huv)

/-- Counterexample showing that both bounds in the unguarded $SO_\alpha(G)$–$\chi_\alpha(G)$
comparison fail for negative exponents: on `pathGraph 3` (connected, `1 ≤ minDegree`, non-regular)
at $\alpha = -2$, $SO_{-2}(P_3) = 2 / 5$ lies strictly below $\chi_{-2}(P_3) / 2^{-1} = 4 / 9$ and
strictly above $\sqrt{2 \cdot 2^{-2} \cdot \chi_{-2}(P_3)} = 1 / 3$. -/
theorem theorem4_3_counterexample_neg :
    (pathGraph 3).Connected ∧ 1 ≤ (pathGraph 3).minDegree ∧ ¬ (pathGraph 3).IsRegular ∧
      generalSomborIndex (pathGraph 3) (-2) <
        (pathGraph 3).generalSumConnectivityIndex (-2) / (2 : ℝ) ^ ((-2 : ℝ) / 2) ∧
      Real.sqrt
          ((#(pathGraph 3).edgeFinset : ℝ) * ((pathGraph 3).maxDegree : ℝ) ^ (-2 : ℝ) *
            (pathGraph 3).generalSumConnectivityIndex (-2)) <
        generalSomborIndex (pathGraph 3) (-2) := by
  have hso : generalSomborIndex (pathGraph 3) (-2) = 2 / 5 := by
    rw [generalSomborIndex_eq_edgeDegreeSum, edgeDegreeSum_pathGraph_of_three_le (by decide)]
    norm_num [Real.rpow_neg]
  have hchi : (pathGraph 3).generalSumConnectivityIndex (-2) = 2 / 9 := by
    rw [SimpleGraph.generalSumConnectivityIndex_def,
      edgeDegreeSum_pathGraph_of_three_le (by decide)]
    norm_num [Real.rpow_neg]
  refine ⟨SimpleGraph.connected_pathGraph.mpr (by decide), by rw [pathGraph_three_minDegree],
    pathGraph_three_not_isRegular, ?_, ?_⟩
  · rw [hso, hchi]; norm_num [Real.rpow_neg]
  · rw [pathGraph_three_card_edgeFinset, pathGraph_three_maxDegree, hchi, hso]
    have hval : ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ (-2 : ℝ) * (2 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 := by
      norm_num [Real.rpow_neg]
    rw [hval, Real.sqrt_sq (by norm_num)]
    norm_num

/-- Counterexample showing that left equality in the $SO_\alpha(G)$–$\chi_\alpha(G)$ comparison
for $\alpha > 0$ does not imply global regularity without connectedness: the disjoint union
$K_2 \sqcup K_3$ (`(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))`) has no isolated
vertices (`1 ≤ minDegree`), is component-regular, is not regular, and achieves left equality for
every $\alpha > 0$. -/
theorem theorem4_3_left_eq_counterexample_disconnected {α : ℝ} (hα : 0 < α) :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))
    1 ≤ G.minDegree ∧ G.IsComponentRegular ∧ ¬ G.IsRegular ∧
      G.generalSumConnectivityIndex α / (2 : ℝ) ^ (α / 2) = generalSomborIndex G α := by
  dsimp only
  refine ⟨one_le_minDegree_top_fin_two_sum_top_fin_three,
    isComponentRegular_top_fin_two_sum_top_fin_three,
    not_isRegular_top_fin_two_sum_top_fin_three, ?_⟩
  exact (theorem4_3_left_eq_iff_isComponentRegular _ hα).mpr
    (by convert isComponentRegular_top_fin_two_sum_top_fin_three)

/-- Specialization at $\alpha = 1$ comparing the Sombor index $SO(G)$ and the first Zagreb index
$M_1(G)$:
$$\frac{M_1(G)}{\sqrt{2}} \le SO(G) \le \sqrt{|E(G)| \cdot \Delta(G) \cdot M_1(G)}.$$ -/
theorem corollary4_4_sombor_firstZagreb :
    G.firstZagrebIndex / Real.sqrt 2 ≤ G.somborIndex ∧
      G.somborIndex ≤
        Real.sqrt ((#G.edgeFinset : ℝ) * (G.maxDegree : ℝ) * G.firstZagrebIndex) := by
  have h := theorem4_3_bounds_of_pos G (α := 1) zero_lt_one
  simpa [Real.sqrt_eq_rpow, SimpleGraph.generalSumConnectivityIndex_one,
    generalSomborIndex_one] using h

/-- Exact characterization of left equality in the $SO(G)$–$M_1(G)$ comparison:
$M_1(G) / \sqrt{2} = SO(G)$ if and only if `G` is component-regular. -/
theorem corollary4_4_left_eq_iff_isComponentRegular :
    G.firstZagrebIndex / Real.sqrt 2 = G.somborIndex ↔ G.IsComponentRegular := by
  have h := theorem4_3_left_eq_iff_isComponentRegular G (α := 1) zero_lt_one
  simpa [Real.sqrt_eq_rpow, SimpleGraph.generalSumConnectivityIndex_one,
    generalSomborIndex_one] using h

/-- On any connected finite simple graph, $M_1(G) / \sqrt{2} = SO(G)$ holds if and only if `G` is
regular. -/
theorem corollary4_4_left_eq_iff_isRegular_of_connected (hconn : G.Connected) :
    G.firstZagrebIndex / Real.sqrt 2 = G.somborIndex ↔ G.IsRegular := by
  have h := theorem4_3_left_eq_iff_isRegular_of_connected G hconn (α := 1) zero_lt_one
  simpa [Real.sqrt_eq_rpow, SimpleGraph.generalSumConnectivityIndex_one,
    generalSomborIndex_one] using h

/-- Disconnected counterexample at $\alpha = 1$: $K_2 \sqcup K_3$ satisfies `1 ≤ minDegree` and
$M_1(G) / \sqrt{2} = SO(G)$ while failing to be regular. -/
theorem corollary4_4_left_eq_counterexample_disconnected :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))
    1 ≤ G.minDegree ∧ G.IsComponentRegular ∧ ¬ G.IsRegular ∧
      G.firstZagrebIndex / Real.sqrt 2 = G.somborIndex := by
  have h := theorem4_3_left_eq_counterexample_disconnected (α := 1) zero_lt_one
  simpa [Real.sqrt_eq_rpow, SimpleGraph.generalSumConnectivityIndex_one,
    generalSomborIndex_one] using h

end SumConnectivityComparison

end Papers.arxiv_2110_03225

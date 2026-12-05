module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, "On Connected Components with
   Many Edges", arXiv:2111.13342, https://arxiv.org/abs/2111.13342, DOI:
   https://doi.org/10.1137/22m1471365. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Trails

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2111_13342.ForestEulerian
import Papers.arxiv_2111_13342.GeneralColoringLowerBound
import Papers.arxiv_2111_13342.MultipartiteInequality

/-!
# Multicolor Trail and Circuit Ramsey Lower Bound (`thm:trailsweak`)

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of the multicolor trail and
circuit Ramsey lower bound (``) from Sammy Luo's paper
*On connected components with many edges* (`main.tex`,
`arXiv:2111.13342`, Section 3.2 lines 355–379).

## Main declarations

- `exists_monochromatic_closed_trail_ge_inv_quad_sub_explicit`,
  `exists_monochromatic_closed_trail_ge_inv_quad_sub`: closed-trail (`Walk u u` with `p.IsTrail`,
  matching the source definition of circuit on line 357) lower bound
  `choose |V| 2 / (|K| ^ 2 - |K| + 5 / 4) - O_k(|V|)` for every nonempty finite vertex set `V`
  and nonempty finite color set `K`.
- `exists_monochromatic_circuit_ge_inv_quad_sub_explicit`,
  `exists_monochromatic_circuit_ge_inv_quad_sub`: strengthened nonempty `Walk.IsCircuit` lower
  bound for all `2 * |K| + 1 ≤ |V|`.
- `exists_two_coloring_fin4_no_monochromatic_circuit`: sharpness witness showing `2 * |K| + 1 ≤ |V|`
  is needed for nonempty circuits (`|V| = 4`, `|K| = 2`).
- `trailRamsey_nonvacuous_witness`: concrete intended-domain non-vacuity checks on `K_5` and `K_4`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.13342`):
- ``, `` (lines 355–379):
  `exists_monochromatic_closed_trail_ge_inv_quad_sub_explicit`,
  `exists_monochromatic_closed_trail_ge_inv_quad_sub`,
  `exists_monochromatic_circuit_ge_inv_quad_sub_explicit`,
  `exists_monochromatic_circuit_ge_inv_quad_sub`,
  `exists_two_coloring_fin4_no_monochromatic_circuit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_13342

open Finset SimpleGraph
open scoped Papers.arxiv_2111_13342

/-! ### Shared arithmetic and graph helpers -/

private lemma two_mul_choose_two_nat (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]; refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m - 1), by ring⟩
  · exact ⟨(2 * m + 1) * m, by simp only [Nat.add_sub_cancel]; ring⟩

private lemma two_mul_choose_two_real (n : ℕ) :
    2 * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | n
  · simp
  · have h := two_mul_choose_two_nat (n + 1); simp only [Nat.add_sub_cancel] at h
    have hr : (2 * Nat.choose (n + 1) 2 : ℝ) = ((n + 1) * n : ℝ) := by exact_mod_cast h
    push_cast at hr ⊢; linarith

private lemma mul_pred_lt_choose_two {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    k * (n - 1) < Nat.choose n 2 := by
  have h2 := two_mul_choose_two_nat n
  have hmul : 2 * k * (n - 1) < n * (n - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h2k : 2 * k * (n - 1) = 2 * (k * (n - 1)) := by ring
  omega

private lemma exists_monochromatic_circuit_of_deleteEdges
    {V K : Type*} [Fintype V] (C : TopEdgeLabeling V K) {F : K → SimpleGraph V}
    (heven : ∀ (a : K) [DecidableRel ((C.labelGraph a).deleteEdges (F a).edgeSet).Adj] (v : V),
      Even (((C.labelGraph a).deleteEdges (F a).edgeSet).degree v))
    (a : K) (c : ((C.labelGraph a).deleteEdges (F a).edgeSet).ConnectedComponent)
    (hpos : 0 < c.toSimpleGraph.edgeSet.ncard) :
    ∃ (u : V) (p : (C.labelGraph a).Walk u u),
      p.IsCircuit ∧ p.length = c.toSimpleGraph.edgeSet.ncard := by
  classical
  obtain ⟨u, q, hq, hlen⟩ :=
    exists_walk_isCircuit_ncard_of_forall_even_degree (fun v ↦ heven a v) c hpos
  let φ := Hom.ofLE ((C.labelGraph a).deleteEdges_le (F a).edgeSet)
  let p : (C.labelGraph a).Walk u u := q.map φ
  have hp_len : p.length = c.toSimpleGraph.edgeSet.ncard := (Walk.length_map φ q).trans hlen
  exact ⟨u, p, ⟨hq.isTrail.map Function.injective_id, fun h ↦ by simp [h] at hp_len; omega⟩, hp_len⟩

private lemma exists_any_monochromatic_circuit
    {V K : Type*} [Fintype V] [Fintype K]
    (hk : 1 ≤ Fintype.card K) (hn : 2 * Fintype.card K + 1 ≤ Fintype.card V)
    (C : TopEdgeLabeling V K) :
    ∃ (a : K) (u : V) (p : (C.labelGraph a).Walk u u), p.IsCircuit := by
  classical
  have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hK_ne : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F, hF, heven⟩ := exists_edgeLabeling_deleteEdges_forest C
  let H : K → SimpleGraph V := fun a ↦ (C.labelGraph a).deleteEdges (F a).edgeSet
  have hd : Nat.choose (Fintype.card V) 2 - Fintype.card K * (Fintype.card V - 1) ≤
      ∑ a : K, (H a).edgeSet.ncard :=
    choose_sub_mul_le_sum_ncard_deleteEdges_labelGraph C fun a ↦ ⟨(hF a).1, (hF a).2.2⟩
  obtain ⟨M, hM_le, a_max, c_max, hc_max⟩ := exists_max_component_edgeSet_ncard H
  have hM_pos : 0 < M := by
    have hch_gt := mul_pred_lt_choose_two hk hn
    by_contra! hM0
    have hzero : ∑ a : K, (H a).edgeSet.ncard = 0 := Finset.sum_eq_zero fun a _ ↦ by
      let _ : Fintype (H a).ConnectedComponent := Fintype.ofFinite _
      rw [← (H a).sum_connectedComponent_ncard_edgeSet]
      exact Finset.sum_eq_zero fun c _ ↦ by have := hM_le a c; omega
    omega
  obtain ⟨u, p, hp, _⟩ :=
    exists_monochromatic_circuit_of_deleteEdges C heven a_max c_max (hc_max ▸ hM_pos)
  exact ⟨a_max, u, p, hp⟩

/-! ### Part 1: General `k`-color trail and circuit Ramsey lower bound -/

section GeneralColorTrailRamsey

private lemma inv_quad_le_of_perturbed_smoothing {k n x z : ℝ}
    (hk : 2 ≤ k) (hn : 120 * k ^ 7 ≤ n) (hz : 0 < z)
    (hx_lb : 1 / k - 2 / n ≤ x) (hx_sq : x ^ 2 ≤ z)
    (hineq : 1 - (k - 1) ^ 2 * z ≤
      (1 - x / Real.sqrt z + Real.sqrt z) ^ 2 + (x / z - 1) * z + 4 * k / n) :
    1 / (k ^ 2 - k + 5 / 4) ≤ z := by
  have hk_pos : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hk7_ge : (128 : ℝ) ≤ k ^ 7 := by
    simpa only [show (2 : ℝ) ^ 7 = 128 by norm_num] using pow_le_pow_left₀ (by norm_num) hk 7
  have hk2_le7 : k ^ 2 ≤ k ^ 7 := pow_le_pow_right₀ hk1 (by decide)
  have hk5_le7 : k ^ 5 ≤ k ^ 7 := pow_le_pow_right₀ hk1 (by decide)
  have hn_pos : 0 < n := by linarith
  set s : ℝ := Real.sqrt z
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hz
  have hs_sq : s ^ 2 = z := Real.sq_sqrt hz.le
  have hx_le_s : x ≤ s := Real.le_sqrt_of_sq_le hx_sq
  have hx_ge_inv_k1 : 1 / (k + 1) ≤ x := by
    have h1 : 2 / n ≤ 1 / (2 * k ^ 2) := (div_le_div_iff₀ hn_pos (by positivity)).mpr (by linarith)
    have h2 : 1 / (k + 1) ≤ 1 / k - 1 / (2 * k ^ 2) := by
      rw [div_sub_div _ _ hk_pos.ne' (by positivity),
        div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith only [hk]
    linarith
  have hx_ge_half : 1 / (2 * k) ≤ x :=
    ((div_le_div_iff₀ (by positivity) (by linarith)).mpr (by linarith)).trans hx_ge_inv_k1
  have hs_ge_inv_k1 : 1 / (k + 1) ≤ s := hx_ge_inv_k1.trans hx_le_s
  have hs_ge_half : 1 / (2 * k) ≤ s := hx_ge_half.trans hx_le_s
  have hQ_bound : (1 - x / s + s) ^ 2 + (x / z - 1) * z ≤
      (1 - (1 / k) / s + s) ^ 2 + ((1 / k) / z - 1) * z + 10 * k / n := by
    by_cases hxk : 1 / k ≤ x
    · linarith [smoothingQuad_le_of_le_sqrt hz hxk hx_le_s, show (0 : ℝ) ≤ 10 * k / n by positivity]
    · push Not at hxk
      have hid : ∀ t : ℝ, z * ((1 - t / s + s) ^ 2 + (t / z - 1) * z) =
          t ^ 2 - (z + 2 * s) * t + z + 2 * z * s := fun t ↦ by
        rw [← hs_sq]; field_simp [hs_pos.ne']; ring
      have hdiff : z * ((1 - x / s + s) ^ 2 + (x / z - 1) * z -
            ((1 - (1 / k) / s + s) ^ 2 + ((1 / k) / z - 1) * z)) =
          (1 / k - x) * (z + 2 * s - (x + 1 / k)) := by
        rw [mul_sub, hid x, hid (1 / k)]; ring
      have h2s : 2 * s ≤ z * (4 * k) := by
        have h1 : 2 ≤ s * (4 * k) := by
          have := mul_le_mul_of_nonneg_left hs_ge_half (by positivity : (0 : ℝ) ≤ 4 * k)
          linarith [show 4 * k * (1 / (2 * k)) = 2 by field_simp [hk_pos.ne']; ring]
        nlinarith only [hs_sq, hs_pos, h1]
      have hzs_le : z + 2 * s - (x + 1 / k) ≤ z * (5 * k) := by
        have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge_half
        nlinarith only [hk, hz, h2s, hx_pos, show (0 : ℝ) < 1 / k by positivity]
      have hmul : (1 / k - x) * (z + 2 * s - (x + 1 / k)) ≤ z * (10 * k / n) := by
        have := (mul_le_mul_of_nonneg_left hzs_le (by linarith)).trans
          (mul_le_mul_of_nonneg_right (by linarith : 1 / k - x ≤ 2 / n) (by positivity))
        linarith [show (2 / n) * (z * (5 * k)) = z * (10 * k / n) by ring]
      linarith [le_of_mul_le_mul_left (hdiff.trans_le hmul) hz]
  let δ : ℝ := k - 1 / s
  have hkd_eq : k - δ = 1 / s := by simp [δ]
  have hkd_pos : 0 < k - δ := hkd_eq.symm ▸ one_div_pos.mpr hs_pos
  have hs_eq : s = 1 / (k - δ) := by rw [hkd_eq, one_div_one_div]
  have hz_eq : z = 1 / (k - δ) ^ 2 := by rw [← hs_sq, hs_eq, one_div_pow]
  have hkd_le_of : ∀ c : ℝ, 0 < c → 1 / c ≤ s → k - δ ≤ c := fun c hc hcs ↦ by
    rw [hkd_eq, div_le_iff₀ hs_pos]
    have := mul_le_mul_of_nonneg_left hcs hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  have hkd_le_2k : k - δ ≤ 2 * k := hkd_le_of (2 * k) (by positivity) hs_ge_half
  have hkd_le_k1 : k - δ ≤ k + 1 := hkd_le_of (k + 1) (by linarith) hs_ge_inv_k1
  have hcleared : 0 ≤ (k - δ ^ 2) ^ 2 - k * (k ^ 2 - δ ^ 2) * (1 - 2 * δ) + 56 * k ^ 5 / n := by
    let P := (1 - (1 / k) / s + s) ^ 2 + ((1 / k) / s ^ 2 - 1) * s ^ 2 - (1 - (k - 1) ^ 2 * s ^ 2)
    have hP_ge : 0 ≤ (P + 14 * k / n) * (k ^ 2 * (k - δ) ^ 2) := mul_nonneg (by
      dsimp only [P]; rw [hs_sq]
      linarith [hineq, hQ_bound, show 4 * k / n + 10 * k / n = 14 * k / n by ring]) (by positivity)
    have hid : P * (k ^ 2 * (k - δ) ^ 2) = (k - δ ^ 2) ^ 2 - k * (k ^ 2 - δ ^ 2) * (1 - 2 * δ) := by
      dsimp only [P]; rw [hs_eq]; field_simp [hk_pos.ne', hkd_pos.ne']; ring
    have herr : (14 * k / n) * (k ^ 2 * (k - δ) ^ 2) ≤ 56 * k ^ 5 / n := by
      have hsq := pow_le_pow_left₀ hkd_pos.le hkd_le_2k 2
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq (sq_nonneg k)) (by positivity : 0 ≤ 14 * k / n)
      linarith [show (14 * k / n) * (k ^ 2 * (2 * k) ^ 2) = 56 * k ^ 5 / n by ring]
    linarith [show (P + 14 * k / n) * (k ^ 2 * (k - δ) ^ 2) =
      P * (k ^ 2 * (k - δ) ^ 2) + (14 * k / n) * (k ^ 2 * (k - δ) ^ 2) by ring]
  by_contra! hz_lt
  have hsq_gt : k ^ 2 - k + 5 / 4 < (k - δ) ^ 2 := by
    rwa [hz_eq, one_div_lt_one_div (sq_pos_of_pos hkd_pos) (by nlinarith only [hk])] at hz_lt
  have hδ_lt_half : δ < 1 / 2 := by nlinarith only [hk, hkd_pos, hsq_gt]
  have hδ_pos : 0 < δ := by
    by_contra! hδ_le
    have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith only [hδ_le, hkd_le_k1]
    have hleft : (k - δ ^ 2) ^ 2 ≤ k ^ 2 := by nlinarith only [hk, hδ2_le, sq_nonneg δ]
    have hright : k * (k ^ 2 - 1) ≤ k * (k ^ 2 - δ ^ 2) * (1 - 2 * δ) := by
      have h1 : k * (k ^ 2 - 1) ≤ k * (k ^ 2 - δ ^ 2) := by nlinarith only [hk, hδ2_le]
      have h2 : 0 ≤ k * (k ^ 2 - δ ^ 2) := by nlinarith only [hk, hδ2_le]
      nlinarith only [h1, h2, hδ_le]
    have hgap : 2 ≤ k * (k ^ 2 - 1) - k ^ 2 := by nlinarith only [hk]
    have herr_lt : 56 * k ^ 5 / n < 2 := (div_lt_iff₀ hn_pos).mpr (by linarith)
    linarith
  have hδ2_lt : δ ^ 2 < 1 / 4 := by nlinarith only [hδ_pos, hδ_lt_half]
  have hkd2_ge3 : 3 ≤ k ^ 2 - δ ^ 2 := by nlinarith only [hk, hδ2_lt]
  have hleft_le_kd2 : (k - δ ^ 2) ^ 2 ≤ k ^ 2 - δ ^ 2 := by
    have : 0 ≤ δ ^ 2 * (2 * k - 1 - δ ^ 2) := mul_nonneg (sq_nonneg δ) (by linarith)
    nlinarith only [this]
  have hlin_le : k * (1 - 2 * δ) - 1 ≤ 20 * k ^ 5 / n := by
    by_cases hneg : k * (1 - 2 * δ) - 1 ≤ 0
    · exact hneg.trans (by positivity)
    · push Not at hneg
      have h3 : 3 * (k * (1 - 2 * δ) - 1) ≤ 56 * k ^ 5 / n :=
        (mul_le_mul_of_nonneg_right hkd2_ge3 hneg.le).trans (by linarith)
      linarith [show 56 * k ^ 5 / n ≤ 3 * (20 * k ^ 5 / n) by
        have : 0 ≤ k ^ 5 / n := by positivity
        linarith [show 56 * k ^ 5 / n = 56 * (k ^ 5 / n) by ring,
          show 3 * (20 * k ^ 5 / n) = 60 * (k ^ 5 / n) by ring]]
  let η : ℝ := 10 * k ^ 4 / n; let a : ℝ := k - 1 / 2 + 1 / (2 * k)
  have hη_le : η ≤ 1 / (12 * k ^ 3) := (div_le_div_iff₀ hn_pos (by positivity)).mpr
    (by linarith [show 10 * k ^ 4 * (12 * k ^ 3) = 120 * k ^ 7 by ring])
  have hkd_le_aη : k - δ ≤ a + η := by
    have hdiv : 1 - 2 * δ ≤ 1 / k + 20 * k ^ 4 / n := le_of_mul_le_mul_left (by
      have heq : k * (1 / k + 20 * k ^ 4 / n) = 1 + 20 * k ^ 5 / n := by field_simp [hk_pos.ne']
      linarith) hk_pos
    dsimp only [a, η]
    linarith [show 2 * (1 / (2 * k)) = 1 / k by field_simp [hk_pos.ne'],
      show 2 * (10 * k ^ 4 / n) = 20 * k ^ 4 / n by ring]
  have ha_lt_k : a < k := by
    have hlt : 1 / (2 * k) < 1 / 2 :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    dsimp only [a]; linarith
  have ha_sq : a ^ 2 = k ^ 2 - k + 5 / 4 - (2 * k - 1) / (4 * k ^ 2) := by
    dsimp only [a]; field_simp [hk_pos.ne']; ring
  have h2aη : 2 * a * η + η ^ 2 ≤ (2 * k - 1) / (4 * k ^ 2) := by
    have hη_pos : 0 < η := by positivity
    have h1 : 2 * a * η ≤ 2 * k * (1 / (12 * k ^ 3)) :=
      (by nlinarith only [ha_lt_k, hη_pos] : 2 * a * η ≤ 2 * k * η).trans
        (mul_le_mul_of_nonneg_left hη_le (by positivity))
    have h2 : η ^ 2 ≤ (1 / (12 * k ^ 3)) ^ 2 := pow_le_pow_left₀ hη_pos.le hη_le 2
    have h3 : 2 * k * (1 / (12 * k ^ 3)) + (1 / (12 * k ^ 3)) ^ 2 ≤ (2 * k - 1) / (4 * k ^ 2) := by
      rw [show 2 * k * (1 / (12 * k ^ 3)) + (1 / (12 * k ^ 3)) ^ 2 =
        (24 * k ^ 4 + 1) / (144 * k ^ 6) by field_simp [hk_pos.ne']; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hk2_le6 : k ^ 2 ≤ k ^ 6 := pow_le_pow_right₀ hk1 (by decide)
      have hk7_ge2 : 2 * k ^ 6 ≤ k ^ 7 := by
        have := mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ k ^ 6)
        linarith [show k * k ^ 6 = k ^ 7 by ring]
      linarith [show (24 * k ^ 4 + 1) * (4 * k ^ 2) = 96 * k ^ 6 + 4 * k ^ 2 by ring,
        show (2 * k - 1) * (144 * k ^ 6) = 288 * k ^ 7 - 144 * k ^ 6 by ring]
    linarith
  have hsq_le := pow_le_pow_left₀ hkd_pos.le hkd_le_aη 2
  linarith [show (a + η) ^ 2 = a ^ 2 + (2 * a * η + η ^ 2) by ring]

private lemma inv_quad_sub_nonpos_of_le {n k : ℕ} (hk : 1 ≤ k) (hn : n ≤ 120 * k ^ 7) :
    (Nat.choose n 2 : ℝ) / ((k : ℝ) ^ 2 - k + 5 / 4) - 60 * (k : ℝ) ^ 7 * n ≤ 0 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdiv := div_le_self (Nat.cast_nonneg (α := ℝ) (Nat.choose n 2))
    (by nlinarith only [hkR] : (1 : ℝ) ≤ (k : ℝ) ^ 2 - k + 5 / 4)
  have hnR : (n : ℝ) ≤ 120 * (k : ℝ) ^ 7 := by exact_mod_cast hn
  nlinarith only [hdiv, two_mul_choose_two_real n, hnR, Nat.cast_nonneg (α := ℝ) n]

private lemma exists_circuit_ge_inv_quad_of_card_one
    {V K : Type*} [Fintype V] [Fintype K]
    (hk1 : Fintype.card K = 1) (hn : 120 ≤ Fintype.card V)
    (C : TopEdgeLabeling V K) :
    ∃ (a : K) (u : V) (p : (C.labelGraph a).Walk u u),
      p.IsCircuit ∧
        (Nat.choose (Fintype.card V) 2 : ℝ) /
          ((Fintype.card K : ℝ) ^ 2 - Fintype.card K + 5 / 4) ≤ p.length := by
  classical
  set n := Fintype.card V
  have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a₀⟩ : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  have hsubK : Subsingleton K := Fintype.card_le_one_iff_subsingleton.mp hk1.le
  obtain ⟨F, hF, heven⟩ := exists_edgeLabeling_deleteEdges_forest C
  let H : K → SimpleGraph V := fun a ↦ (C.labelGraph a).deleteEdges (F a).edgeSet
  have hd : Nat.choose n 2 - Fintype.card K * (n - 1) ≤ ∑ a : K, (H a).edgeSet.ncard :=
    choose_sub_mul_le_sum_ncard_deleteEdges_labelGraph C fun a ↦ ⟨(hF a).1, (hF a).2.2⟩
  have hunivK : (Finset.univ : Finset K) = {a₀} := by ext a; simp [Subsingleton.elim a a₀]
  rw [hunivK, Finset.sum_singleton, hk1, one_mul] at hd
  obtain ⟨c, hc⟩ := exists_connectedComponent_edgeFinset_card_mul_ge
    (IsCompleteMultipartite.top (α := V)) (le_top : H a₀ ≤ ⊤)
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, card_edgeFinset_toSimpleGraph_eq_ncard,
    card_edgeFinset_top_eq_card_choose_two] at hc
  have hN_pos : 0 < Nat.choose n 2 := Nat.choose_pos (by omega)
  have h10 : 10 * (n - 1) ≤ Nat.choose n 2 := by nlinarith only [two_mul_choose_two_nat n, hn]
  have h9 : 9 * Nat.choose n 2 ≤ 10 * (H a₀).edgeSet.ncard := by omega
  have h81_sq : 81 * Nat.choose n 2 ^ 2 ≤ 100 * c.toSimpleGraph.edgeSet.ncard * Nat.choose n 2 := by
    have hpow := Nat.pow_le_pow_left h9 2
    nlinarith only [hpow, hc]
  have h81 : 81 * Nat.choose n 2 ≤ 100 * c.toSimpleGraph.edgeSet.ncard :=
    Nat.le_of_mul_le_mul_right (by nlinarith only [h81_sq]) hN_pos
  have hc_pos : 0 < c.toSimpleGraph.edgeSet.ncard := by omega
  obtain ⟨u, p, hp_circ, hp_len⟩ :=
    exists_monochromatic_circuit_of_deleteEdges C heven a₀ c hc_pos
  refine ⟨a₀, u, p, hp_circ, ?_⟩
  rw [hp_len, hk1, Nat.cast_one, show (1 : ℝ) ^ 2 - 1 + 5 / 4 = 5 / 4 by norm_num]
  have h81R : 81 * (Nat.choose n 2 : ℝ) ≤ 100 * (c.toSimpleGraph.edgeSet.ncard : ℝ) := by
    exact_mod_cast h81
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.choose n 2)]

private lemma exists_circuit_ge_inv_quad_of_large
    {V K : Type*} [Fintype V] [Fintype K]
    (hk : 2 ≤ Fintype.card K) (hn : 120 * Fintype.card K ^ 7 ≤ Fintype.card V)
    (C : TopEdgeLabeling V K) :
    ∃ (a : K) (u : V) (p : (C.labelGraph a).Walk u u),
      p.IsCircuit ∧
        (Nat.choose (Fintype.card V) 2 : ℝ) /
          ((Fintype.card K : ℝ) ^ 2 - Fintype.card K + 5 / 4) ≤ p.length := by
  classical
  have hk_pow : 128 ≤ Fintype.card K ^ 7 :=
    (by norm_num : 128 = 2 ^ 7).trans_le (Nat.pow_le_pow_left hk 7)
  have h2k1 : 2 * Fintype.card K + 1 ≤ Fintype.card V := by
    have := Nat.le_self_pow (by decide : 7 ≠ 0) (Fintype.card K); omega
  have hn2 : 2 ≤ Fintype.card V := by omega
  have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hK_ne : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F, hF, heven⟩ := exists_edgeLabeling_deleteEdges_forest C
  let H : K → SimpleGraph V := fun a ↦ (C.labelGraph a).deleteEdges (F a).edgeSet
  have hdisj : Pairwise fun a b ↦ Disjoint (H a) (H b) := fun a b hab ↦
    (C.pairwise_disjoint_labelGraph hab).mono ((C.labelGraph a).deleteEdges_le _)
      ((C.labelGraph b).deleteEdges_le _)
  let d : ℕ := Fintype.card K * (Fintype.card V - 1)
  have hd : Nat.choose (Fintype.card V) 2 - d ≤ ∑ a : K, (H a).edgeSet.ncard :=
    choose_sub_mul_le_sum_ncard_deleteEdges_labelGraph C fun a ↦ ⟨(hF a).1, (hF a).2.2⟩
  obtain ⟨M, hM_le, a_max, c_max, hc_max⟩ := exists_max_component_edgeSet_ncard H
  have hM_pos : 0 < M := by
    have hch_gt := mul_pred_lt_choose_two (by omega) h2k1
    by_contra! hM0
    have hzero : ∑ a : K, (H a).edgeSet.ncard = 0 := Finset.sum_eq_zero fun a _ ↦ by
      let _ : Fintype (H a).ConnectedComponent := Fintype.ofFinite _
      rw [← (H a).sum_connectedComponent_ncard_edgeSet]
      exact Finset.sum_eq_zero fun c _ ↦ by have := hM_le a c; omega
    omega
  obtain ⟨k₀, _, hx_lb, hx_sq, _, hineq⟩ :=
    partialColoring_smoothing_reduction hn2 hk H hdisj d M hd hM_pos hM_le ⟨a_max, c_max, hc_max⟩
  set N : ℝ := (Nat.choose (Fintype.card V) 2 : ℝ); set kR : ℝ := (Fintype.card K : ℝ)
  set nR : ℝ := (Fintype.card V : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hn2)
  have hkR_ge : 2 ≤ kR := by dsimp only [kR]; exact_mod_cast hk
  have hnR_ge : 120 * kR ^ 7 ≤ nR := by dsimp only [kR, nR]; exact_mod_cast hn
  have hnR_pos : 0 < nR := Nat.cast_pos.mpr (by omega)
  have hnR1_pos : 0 < nR - 1 := by
    have : (2 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn2
    linarith
  have hd_cast : (d : ℝ) = kR * (nR - 1) := by
    dsimp only [d, kR, nR]; rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hN_eq : N = nR * (nR - 1) / 2 := by linarith [two_mul_choose_two_real (Fintype.card V)]
  rw [show (d : ℝ) / (kR * N) = 2 / nR by
    rw [hd_cast, hN_eq]; field_simp [(by linarith : kR ≠ 0), hnR_pos.ne', hnR1_pos.ne']] at hx_lb
  rw [show 2 * (d : ℝ) / N = 4 * kR / nR by
    rw [hd_cast, hN_eq]; field_simp [hnR_pos.ne', hnR1_pos.ne']; ring] at hineq
  have hz_ge := inv_quad_le_of_perturbed_smoothing hkR_ge hnR_ge
    (div_pos (Nat.cast_pos.mpr hM_pos) hN_pos) hx_lb hx_sq hineq
  have hM_ge : N / (kR ^ 2 - kR + 5 / 4) ≤ (M : ℝ) := by
    have := mul_le_mul_of_nonneg_right hz_ge hN_pos.le
    rwa [div_mul_cancel₀ _ hN_pos.ne', one_div_mul_eq_div] at this
  obtain ⟨u, p, hp_circ, hp_len⟩ :=
    exists_monochromatic_circuit_of_deleteEdges C heven a_max c_max (hc_max ▸ hM_pos)
  exact ⟨a_max, u, p, hp_circ, by rwa [hp_len, hc_max]⟩

/-- Explicit `O_k(n)` multicolor circuit Ramsey lower bound: for every nonempty finite color set
`K` and every finite vertex set `V` with `2 * |K| + 1 ≤ |V|`, every `K`-edge-coloring of the
complete graph on `V` contains a monochromatic circuit of length at least
`choose |V| 2 / (|K| ^ 2 - |K| + 5 / 4) - 60 * |K| ^ 7 * |V|`. -/
theorem exists_monochromatic_circuit_ge_inv_quad_sub_explicit
    {V K : Type*} [Fintype V] [Fintype K] [Nonempty K]
    (hn : 2 * Fintype.card K + 1 ≤ Fintype.card V)
    (C : TopEdgeLabeling V K) :
    ∃ (a : K) (u : V) (p : (C.labelGraph a).Walk u u),
      p.IsCircuit ∧
        (Nat.choose (Fintype.card V) 2 : ℝ) /
          ((Fintype.card K : ℝ) ^ 2 - Fintype.card K + 5 / 4) -
          60 * (Fintype.card K : ℝ) ^ 7 * Fintype.card V ≤ p.length := by
  have hk1 : 1 ≤ Fintype.card K := Fintype.card_pos
  by_cases hbig : 120 * Fintype.card K ^ 7 ≤ Fintype.card V
  · have hnn : (0 : ℝ) ≤ 60 * (Fintype.card K : ℝ) ^ 7 * Fintype.card V := by positivity
    by_cases hk2 : 2 ≤ Fintype.card K
    · obtain ⟨a, u, p, hp, hlen⟩ := exists_circuit_ge_inv_quad_of_large hk2 hbig C
      exact ⟨a, u, p, hp, by linarith⟩
    · have hkeq1 : Fintype.card K = 1 := by omega
      rw [hkeq1, one_pow, mul_one] at hbig
      obtain ⟨a, u, p, hp, hlen⟩ := exists_circuit_ge_inv_quad_of_card_one hkeq1 hbig C
      exact ⟨a, u, p, hp, by linarith⟩
  · obtain ⟨a, u, p, hp⟩ := exists_any_monochromatic_circuit hk1 hn C
    exact ⟨a, u, p, hp, (inv_quad_sub_nonpos_of_le hk1 (by omega)).trans (Nat.cast_nonneg _)⟩

/-- Asymptotic `O_k(n)` multicolor circuit Ramsey lower bound: for every nonempty finite color set
`K`, there exists `C_k > 0` such that every `K`-edge-coloring of the complete graph on any finite
vertex set `V` with `2 * |K| + 1 ≤ |V|` contains a monochromatic circuit of length at least
`choose |V| 2 / (|K| ^ 2 - |K| + 5 / 4) - C_k * |V|`. -/
theorem exists_monochromatic_circuit_ge_inv_quad_sub
    {K : Type*} [Fintype K] [Nonempty K] :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ {V : Type*} [Fintype V], 2 * Fintype.card K + 1 ≤ Fintype.card V →
        ∀ C : TopEdgeLabeling V K,
          ∃ (a : K) (u : V) (p : (C.labelGraph a).Walk u u),
            p.IsCircuit ∧
              (Nat.choose (Fintype.card V) 2 : ℝ) /
                ((Fintype.card K : ℝ) ^ 2 - Fintype.card K + 5 / 4) -
                C_k * Fintype.card V ≤ p.length :=
  ⟨60 * (Fintype.card K : ℝ) ^ 7, by
      have : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos; positivity,
    fun hn C ↦ exists_monochromatic_circuit_ge_inv_quad_sub_explicit hn C⟩

/-- Explicit `O_k(n)` multicolor closed-trail Ramsey lower bound valid for every nonempty finite
vertex set `V` (without any minimum-vertex threshold) and every nonempty finite color set `K`. -/
theorem exists_monochromatic_closed_trail_ge_inv_quad_sub_explicit
    {V K : Type*} [Fintype V] [Nonempty V] [Fintype K] [Nonempty K]
    (C : TopEdgeLabeling V K) :
    ∃ (a : K) (u : V) (p : (C.labelGraph a).Walk u u),
      p.IsTrail ∧
        (Nat.choose (Fintype.card V) 2 : ℝ) /
          ((Fintype.card K : ℝ) ^ 2 - Fintype.card K + 5 / 4) -
          60 * (Fintype.card K : ℝ) ^ 7 * Fintype.card V ≤ p.length := by
  by_cases hn : 2 * Fintype.card K + 1 ≤ Fintype.card V
  · obtain ⟨a, u, p, hp, hlen⟩ := exists_monochromatic_circuit_ge_inv_quad_sub_explicit hn C
    exact ⟨a, u, p, hp.isTrail, hlen⟩
  · obtain ⟨u⟩ := ‹Nonempty V›
    obtain ⟨a⟩ := ‹Nonempty K›
    have hk1 : 1 ≤ Fintype.card K := Fintype.card_pos
    have hpow := Nat.le_self_pow (by decide : 7 ≠ 0) (Fintype.card K)
    refine ⟨a, u, Walk.nil, Walk.IsTrail.nil, ?_⟩
    simpa only [Walk.length_nil, Nat.cast_zero] using inv_quad_sub_nonpos_of_le hk1 (by omega)

/-- Asymptotic `O_k(n)` multicolor closed-trail Ramsey lower bound valid for every nonempty finite
vertex set `V` and every nonempty finite color set `K`. -/
theorem exists_monochromatic_closed_trail_ge_inv_quad_sub
    {K : Type*} [Fintype K] [Nonempty K] :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] (C : TopEdgeLabeling V K),
        ∃ (a : K) (u : V) (p : (C.labelGraph a).Walk u u),
          p.IsTrail ∧
            (Nat.choose (Fintype.card V) 2 : ℝ) /
              ((Fintype.card K : ℝ) ^ 2 - Fintype.card K + 5 / 4) -
              C_k * Fintype.card V ≤ p.length :=
  ⟨60 * (Fintype.card K : ℝ) ^ 7, by
      have : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos; positivity,
    fun C ↦ exists_monochromatic_closed_trail_ge_inv_quad_sub_explicit C⟩

private lemma not_isCircuit_of_card_eq_three_of_odd_degree
    {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    (hcard : #G.edgeFinset = 3) {w : Fin 4} (hodd : Odd (G.degree w))
    {u : Fin 4} (p : G.Walk u u) : ¬ p.IsCircuit := by
  intro hp
  have h3 := hp.three_le_length
  have hsub : hp.isTrail.edgesFinset ⊆ G.edgeFinset :=
    fun _ he ↦ mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have hcard_S : #hp.isTrail.edgesFinset = p.length := by rw [← p.length_edges]; rfl
  have heq : hp.isTrail.edgesFinset = G.edgeFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have heul : p.IsEulerian := hp.isTrail.isEulerian_of_forall_mem fun e he ↦
    show e ∈ hp.isTrail.edgesFinset from heq ▸ mem_edgeFinset.mpr he
  exact Nat.not_even_iff_odd.mpr hodd ((heul.even_degree_iff (w := w)).mpr fun h ↦ (h rfl).elim)

/-- Sharpness counterexample for the `2 * |K| + 1 ≤ |V|` circuit-existence threshold at `|V| = 4`,
`|K| = 2`: decomposing `K_4` into the spanning path `P_4` and its complement `P_4ᶜ` produces a
2-edge-coloring with no monochromatic circuit of any length. -/
theorem exists_two_coloring_fin4_no_monochromatic_circuit :
    ∃ C : TopEdgeLabeling (Fin 4) (Fin 2),
      ∀ (a : Fin 2) (u : Fin 4) (p : (C.labelGraph a).Walk u u), ¬ p.IsCircuit := by
  classical
  let P4 : SimpleGraph (Fin 4) := pathGraph 4
  let C₀ : TopEdgeLabeling (Fin 4) (Fin 2) := fun e ↦ if e.1 ∈ P4.edgeSet then 0 else 1
  have hC0 : C₀.labelGraph 0 = P4 := by
    ext u w; rw [EdgeLabeling.labelGraph_adj]; simp only [top_adj, C₀, mem_edgeSet]
    exact ⟨fun ⟨_, h⟩ ↦ by by_cases hp : P4.Adj u w <;> simp_all,
      fun h ↦ ⟨h.ne, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim⟩⟩
  have hC1 : C₀.labelGraph 1 = P4ᶜ := by
    ext u w; rw [EdgeLabeling.labelGraph_adj]; simp only [top_adj, C₀, mem_edgeSet, compl_adj]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun hp ↦ by simp [hp] at h⟩,
      fun ⟨hne, hnot⟩ ↦ ⟨hne, ite_eq_right_iff.mpr fun hp ↦ (hnot hp).elim⟩⟩
  have hcard3 : ∀ (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (S : Finset (Fin 4 × Fin 4)),
      (∀ q : Fin 4 × Fin 4, G.Adj q.1 q.2 ↔ q ∈ S) → #S = 6 → #G.edgeFinset = 3 :=
    fun G _ S hS h6 ↦ by
      have h2 := G.two_mul_card_edgeFinset
      rw [show (Finset.univ.filter fun q : Fin 4 × Fin 4 ↦ G.Adj q.1 q.2) = S from by
        ext q; simp [hS], h6] at h2; omega
  have hP4_card : #P4.edgeFinset = 3 := hcard3 P4
    {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)}
    (fun ⟨u, v⟩ ↦ by fin_cases u <;> fin_cases v <;> simp [P4, pathGraph_adj]) (by decide)
  have hP4c_card : #(P4ᶜ : SimpleGraph (Fin 4)).edgeFinset = 3 := hcard3 P4ᶜ
    {(0, 2), (2, 0), (0, 3), (3, 0), (1, 3), (3, 1)}
    (fun ⟨u, v⟩ ↦ by fin_cases u <;> fin_cases v <;> simp [P4, compl_adj, pathGraph_adj])
    (by decide)
  have hP4_deg0 : P4.degree 0 = 1 := by
    rw [← card_neighborFinset_eq_degree, show P4.neighborFinset 0 = {1} from by
      ext v; rw [mem_neighborFinset]; fin_cases v <;> simp [P4, pathGraph_adj], card_singleton]
  have hP4c_deg1 : (P4ᶜ : SimpleGraph (Fin 4)).degree 1 = 1 := by
    rw [← card_neighborFinset_eq_degree, show (P4ᶜ : SimpleGraph (Fin 4)).neighborFinset 1 = {3}
      from by ext v; rw [mem_neighborFinset]; fin_cases v <;> simp [P4, compl_adj, pathGraph_adj],
      card_singleton]
  refine ⟨C₀, fun a u p ↦ ?_⟩
  fin_cases a
  · revert p; change ∀ p : (C₀.labelGraph 0).Walk u u, ¬ p.IsCircuit; rw [hC0]; intro p
    exact not_isCircuit_of_card_eq_three_of_odd_degree hP4_card (w := 0)
      (by rw [hP4_deg0]; decide) p
  · revert p; change ∀ p : (C₀.labelGraph 1).Walk u u, ¬ p.IsCircuit; rw [hC1]; intro p
    exact not_isCircuit_of_card_eq_three_of_odd_degree hP4c_card (w := 1)
      (by rw [hP4c_deg1]; decide) p

end GeneralColorTrailRamsey

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Concrete non-vacuity witness: confirms that the general `k = 2` circuit bound holds on `K_5`,
while `K_4` admits a circuit-free `2`-coloring. -/
theorem trailRamsey_nonvacuous_witness :
    (∀ C : TopEdgeLabeling (Fin 5) (Fin 2),
      ∃ (a : Fin 2) (u : Fin 5) (p : (C.labelGraph a).Walk u u), p.IsCircuit) ∧
    (∃ C : TopEdgeLabeling (Fin 4) (Fin 2),
      ∀ (a : Fin 2) (u : Fin 4) (p : (C.labelGraph a).Walk u u), ¬ p.IsCircuit) := by
  refine ⟨fun C ↦ ?_, exists_two_coloring_fin4_no_monochromatic_circuit⟩
  obtain ⟨a, u, p, hp, _⟩ :=
    exists_monochromatic_circuit_ge_inv_quad_sub_explicit (V := Fin 5) (K := Fin 2)
      (by decide) C
  exact ⟨a, u, p, hp⟩

end NonVacuity

end Papers.arxiv_2111_13342
